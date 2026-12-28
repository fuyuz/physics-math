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
A change in a file therefore also leads to a new check of all files that depend on it.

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
  let tasks ← modules.mapM fun m => return (m, ← IO.asTask do
    let mut h := mixHash base (hash m)
    for f in ← dataFiles m do h := mixHash h (hash (← IO.FS.readBinFile f))
    return (h, ← sourceImports m))
  let mut own : Std.HashMap Name (UInt64 × Array Name) := {}
  for (m, t) in tasks do own := own.insert m (← IO.ofExcept t.get)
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

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let all := args == ["--all"]
  unless all || args.isEmpty do throw <| IO.userError "usage: CheckKernel.lean [--all]"
  let modules ← projectModules
  let keys ← computeKeys modules
  let known ← if ← record.pathExists then IO.FS.lines record else pure #[]
  let known := Std.HashSet.ofArray known
  let mut passed : Array Name := #[]
  let mut failed : Nat := 0
  if all then
    let child ← IO.Process.spawn { cmd := "leanchecker", args := #[project.toString] }
    if (← child.wait) == 0 then
      for m in modules do checkImports m (← readModuleData (← dataFiles m)[0]!).1
      passed := modules
    else
      failed := 1
  else
    let todo := modules.filter fun m => !known.contains s!"{keys[m]!}"
    let tasks ← todo.mapM fun m => return (m, ← IO.asTask (replay m))
    let mut declarations := 0
    for (m, t) in tasks do
      match t.get with
      | .ok n => declarations := declarations + n; passed := passed.push m
      | .error e => IO.eprintln s!"the kernel rejects {m}: {e}"; failed := failed + 1
    IO.println s!"{todo.size} of {modules.size} files checked, {declarations} declarations; the \
      other files passed before and have not changed"
  -- What was checked must be what the keys describe.
  let keysAfter ← computeKeys modules
  if modules.any fun m => keysAfter[m]! != keys[m]! then
    throw <| IO.userError "the compiled files changed during the check: run it again"
  let new := passed.filterMap fun m =>
    let k := s!"{keys[m]!}"
    if known.contains k then none else some k
  if new.size > 0 then
    IO.FS.withFile record .append fun h => new.forM h.putStrLn
  if all && failed == 0 then IO.println s!"all {modules.size} files checked"
  return if failed == 0 then 0 else 1
