import PhysicsMath
import Lean

/-!
Checks every declaration of the project, including private and generated ones. Run it with
`mise run check`.

It fails if a declaration depends on an axiom other than the three standard axioms of Lean. This
also finds `sorry`, which Lean treats as the axiom `sorryAx`, and `native_decide`. It then lists the
declarations in the `Postulates` files, because whether those describe nature correctly has to be
judged by people.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut bad : Array MessageData := #[]
  let mut postulates : Array MessageData := #[]
  for h : i in [0:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]
    unless (`PhysicsMath).isPrefixOf mod do continue
    for n in env.header.moduleData[i]!.constNames do
      count := count + 1
      let axs ← liftCoreM (collectAxioms n)
      let extra := axs.filter (!allowed.contains ·)
      unless extra.isEmpty do bad := bad.push m!"{n} ({mod}) uses {extra}"
      if mod.getString! == "Postulates" && (← liftCoreM (findDocString? env n)).isSome
          && !env.isProjectionFn n then
        postulates := postulates.push m!"{n}"
  if count == 0 then throwError "no declarations found"
  unless bad.isEmpty do
    throwError "{bad.size} declarations use other axioms:\n{MessageData.joinSep bad.toList "\n"}"
  logInfo m!"{count} declarations checked, only standard axioms used.\n\
    Physical postulates:\n{MessageData.joinSep postulates.toList "\n"}"
