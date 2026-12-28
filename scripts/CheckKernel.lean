import Lean.CoreM
import Lean.Elab.ParseImportsFast
import Lean.Replay

/-!
Checks the proofs of the project again with the Lean kernel. Run it with `mise run check` or
`mise run check:full`.

Without arguments it checks only the files that have not passed yet in their present form. The
result for a file depends only on the file and on what it imports, so each file gets a **key**: a
hash of its compiled data, of the keys of the project files it imports, of the Lean version and of
the versions of the packages. The keys of the files that passed are kept in `.lake/kernel-checked`.
A change in a file therefore also leads to a new check of all files that depend on it. Keys are
written while the check runs, so a check that was stopped continues where it was.

With `--all` it runs `leanchecker`, the checker that comes with Lean, on the whole project, and
records the keys if that succeeds.
-/

open Lean System

/-- Bump this number to discard all records, if the way of checking changes. -/
def checkerVersion : UInt64 := 1

def project : Name := `PhysicsMath

def record : FilePath := ".lake/kernel-checked"

/-- All modules of the project, found from the source files. -/
def projectModules : IO (Array Name) := do
  let files ← FilePath.walkDir (project.toString : FilePath)
  let mut modules := #[project]
  for f in files do
    if f.extension == some "lean" then
      modules := modules.push <|
        (f.withExtension "").components.foldl (fun n c => n.str c) Name.anonymous
  return modules.qsort Name.lt

/-- The files with the compiled data of a module: the public part first, the most private part
last. -/
def dataFiles (module : Name) : IO (Array FilePath) := do
  let file ← findOLean module
  unless ← file.pathExists do
    throw <| IO.userError s!"{module} is not built"
  let mut files := #[file]
  for level in [OLeanLevel.server, OLeanLevel.private] do
    let part := level.adjustFileName file
    unless ← part.pathExists do break
    files := files.push part
  return files

/-- The modules of the project among `imports`. -/
def projectImports (imports : Array Import) : Array Name :=
  (imports.map (·.module)).filter project.isPrefixOf

/-- The modules of the project that the source file of `module` imports. -/
def sourceImports (module : Name) : IO (Array Name) := do
  let file := modToFilePath "." module "lean"
  return projectImports (← parseImports' (← IO.FS.readFile file) file.toString).imports

/-- The keys use the imports in the source file, so these have to agree with the compiled data. -/
def checkImports (module : Name) (data : ModuleData) : IO Unit := do
  unless projectImports data.imports == (← sourceImports module) do
    throw <| IO.userError s!"the imports of {module} have changed since it was built"

/-- The hash of what all keys depend on: this checker, Lean and the packages. -/
def baseKey : IO UInt64 := do
  let manifest ← IO.FS.readBinFile "lake-manifest.json"
  return mixHash checkerVersion <| mixHash (hash (Lean.versionString ++ Lean.githash)) (hash manifest)

/-- The keys of all modules of the project. -/
def computeKeys (modules : Array Name) : IO (Std.HashMap Name UInt64) := do
  let base ← baseKey
  let mut own : Std.HashMap Name (UInt64 × Array Name) := {}
  for m in modules do
    let mut h := mixHash base (hash m)
    for f in ← dataFiles m do h := mixHash h (hash (← IO.FS.readBinFile f))
    own := own.insert m (h, ← sourceImports m)
  let mut keys : Std.HashMap Name UInt64 := {}
  -- Depth first, without recursion: a module is finished after everything that it imports.
  for m in modules do
    let mut stack := [m]
    while !stack.isEmpty do
      let n := stack.head!
      if keys.contains n then stack := stack.tail; continue
      let some (h, imports) := own[n]?
        | throw <| IO.userError s!"{n} is imported, but its source file does not exist"
      let missing := imports.filter (!keys.contains ·)
      if missing.isEmpty then
        keys := keys.insert n (imports.foldl (fun k i => mixHash k keys[i]!) h)
        stack := stack.tail
      else
        stack := missing.toList ++ stack
  return keys

/-- Checks all declarations of one module with the kernel, starting from what the module imports.
These are the steps of `replayFromImports` in `LeanChecker.lean`, which comes with Lean. -/
unsafe def replay (module : Name) : IO Nat := do
  let parts ← readModuleDataParts (← dataFiles module)
  let some (publicPart, _) := parts[0]? | throw <| IO.userError s!"{module} has no data"
  let some (lastPart, _) := parts.back? | throw <| IO.userError s!"{module} has no data"
  checkImports module publicPart
  let (_, s) ← importModulesCore publicPart.imports |>.run
  let env ← finalizeImport s publicPart.imports {} 0 false false (isModule := true)
  let mut constants := {}
  for name in lastPart.constNames, info in lastPart.constants do
    constants := constants.insert name info
  discard <| env.toKernelEnv.replay constants
  env.freeRegions
  return lastPart.constNames.size

/-- Checks the given modules and prints a line for each one that passes. -/
unsafe def checkFiles (modules : List Name) : IO UInt32 := do
  let mut code := 0
  for m in modules do
    try
      let n ← replay m
      IO.println s!"{m} {n}"
    catch e =>
      IO.eprintln s!"the kernel check of {m} failed: {e}"
      code := 1
  return code

/-- Runs `checkFiles` in a process of its own and returns the modules that passed with their numbers
of declarations. Several processes with one thread need less time than one process with several
threads, which hinder each other when they map the imported files into memory. -/
def runCheckFiles (modules : Array Name) : IO (Array (Name × Nat)) := do
  let child ← IO.Process.spawn {
    cmd := (← IO.appPath).toString
    args := #["-j1", "--run", "scripts/CheckKernel.lean", "--files"] ++ modules.map (·.toString)
    stdout := .piped }
  let output ← child.stdout.readToEnd
  discard child.wait
  return output.splitOn "\n" |>.toArray.filterMap fun line =>
    match line.splitOn " " with
    | [m, n] => n.toNat?.map (m.toName, ·)
    | _ => none

/-- Writes the keys of modules that passed. What was checked must be what the keys describe, so the
keys are computed again. -/
def recordPassed (modules passed : Array Name) (keys : Std.HashMap Name UInt64) : IO Unit := do
  let keysNow ← computeKeys modules
  if passed.any fun m => keysNow[m]! != keys[m]! then
    throw <| IO.userError "the compiled files changed during the check: run it again"
  IO.FS.withFile record .append fun h => passed.forM fun m => h.putStrLn s!"{keys[m]!}"

/-- Checks the files without a recorded key. Returns whether all of them passed. -/
def checkChanged (modules : Array Name) (keys : Std.HashMap Name UInt64) : IO Bool := do
  let known ← if ← record.pathExists then IO.FS.lines record else pure #[]
  let known := Std.HashSet.ofArray known
  let todo := modules.filter fun m => !known.contains s!"{keys[m]!}"
  -- Small parts share the work evenly, but every part has to start a process.
  let size := max 1 (min 16 (todo.size / 8))
  let parts := (Array.range ((todo.size + size - 1) / size)).map fun i =>
    todo.extract (i * size) ((i + 1) * size)
  let tasks ← parts.mapM fun part => IO.asTask (runCheckFiles part)
  let mut count := 0
  let mut declarations := 0
  let mut new : Array Name := #[]
  for h : i in [0:tasks.size] do
    for (m, n) in ← IO.ofExcept tasks[i].get do
      new := new.push m
      declarations := declarations + n
    if new.size ≥ 100 || i + 1 == tasks.size then
      recordPassed modules new keys
      count := count + new.size
      new := #[]
  IO.println s!"{todo.size} of {modules.size} files checked, {count} passed with {declarations} \
    declarations; the other files passed before and have not changed"
  return count == todo.size

/-- Runs `leanchecker` on the whole project. Returns whether all files passed. -/
def checkAll (modules : Array Name) (keys : Std.HashMap Name UInt64) : IO Bool := do
  let child ← IO.Process.spawn { cmd := "leanchecker", args := #[project.toString] }
  unless (← child.wait) == 0 do return false
  for m in modules do checkImports m (← readModuleData (← dataFiles m)[0]!).1
  recordPassed modules modules keys
  IO.println s!"all {modules.size} files checked"
  return true

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  if let "--files" :: files := args then return ← checkFiles (files.map String.toName)
  unless args.isEmpty || args == ["--all"] do
    throw <| IO.userError "usage: CheckKernel.lean [--all]"
  let modules ← projectModules
  let keys ← computeKeys modules
  let passed ← if args.isEmpty then checkChanged modules keys else checkAll modules keys
  return if passed then 0 else 1
