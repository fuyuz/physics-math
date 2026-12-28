# physics-math

Read `README.md` first: its principles and layout rules are binding.

## Rules

- Depend on Mathlib only. Do not use or copy code from Physlib / PhysLean or other physics libraries.
- Write everything in the repository in English: documentation, comments and commit messages.
- Never use `axiom`, `sorry`, `admit` or `native_decide`, and never turn off `warningAsError`.
- Put physical assumptions only in the `Postulates.lean` of a theory (see "Postulates" in `README.md`). Everything else is a definition or a theorem. If a result seems to need another assumption, report it instead of adding it.
- Never weaken a statement, or add a hypothesis that amounts to the conclusion, to make a proof go through. Report the problem instead.
- Do not change the Lean or Mathlib version as part of other work.

- Merge into `main` only after `mise run check` has passed on exactly the commit that is merged, and after reading the new definitions and postulates. After a refactoring pass, or a change of the Lean or Mathlib version, `mise run check:full` has to pass instead.

## File format

Follow `PhysicsMath/ClassicalMechanics/Newtonian/Energy.lean`: `module`, then `public import` lines, a `/-! ... -/` header (title, physical assumptions, main results, references), `@[expose] public section`, and the namespace. Every definition, structure field with physical meaning, and main theorem has a docstring.

Import the Mathlib files you use directly. "The environment does not contain `HasFDerivAtFilter.foo`" for a call like `h.foo` with `h : HasDerivAt ..` usually means that the file defining `HasDerivAt.foo` is not imported.

## Proofs

- Do not close a goal by unfolding arithmetic: no `rfl`, `exact`, `change` or `show` between terms in `ℝ`, `ℝ≥0`, `ℝ≥0∞` or `ℂ` that look different. Use `push_cast`, `ring` or named lemmas. Such steps can pass the build quickly and still be very expensive for the independent kernel check.
- Before you report, go through your theorems once more: remove hypotheses that are unused or follow from the others, look for shorter proofs, and move lemmas without physical content to `Mathematics/`.

## Refactoring

After about every three merged topics, one pass goes over a part of the library, rotating through the fields: superfluous hypotheses, postulates that follow from others, shared mathematics and duplicates, shorter proofs. It never weakens a statement, and it does not change a postulate without review.

## Working in a worktree

`.lake` is not tracked, so a new worktree has no Mathlib build. Clone it from the main checkout instead of downloading it again. Use `/bin/cp`, because a GNU `cp` on the `PATH` does not support `-c` (copy-on-write):

```sh
/bin/cp -cR /path/to/main/checkout/.lake .lake
```

If `lake build` starts to build or download Mathlib, the clone is missing: stop it and clone again.

Do not commit `PhysicsMath.lean` from a worktree. `lake build` checks every file without it, and it is regenerated with `mise run sync` after merging.

Keep the CPU load low, because several agents and other programs share the machine:

- Prefix every Lean command with `LEAN_NUM_THREADS=2 nice -n 10`, and run one at a time.
- Check single files with `lake env lean path/to/File.lean` or `lake build PhysicsMath.Some.Module`, and run the full `lake build` once before each commit.
- Do not run `leanchecker`, `mise run check` or `mise run check:full`. That is done once after merging, for several branches together.
- At most three agents work at the same time.

Put scratch files in a directory of your own, because agents may share the scratchpad. Look up lemma names with grep in `.lake/packages/mathlib` instead of guessing.

## Delegated work

- Create or change files only in the directories assigned to you. If an existing definition is wrong or unusable, report it.
- If a lemma resists after about 8 serious attempts, stop working on it, continue with the parts that do not depend on it, and report it. It goes to a stronger model.
- Commit to the branch of your worktree in logical steps. Everything committed passes `lake build`, except that a stuck draft may go in a separate last commit whose message starts with `wip:`. Do not merge or push.
- Report: branch and worktree path; files and exact Lean statements of the postulates and main theorems; the output of `#print axioms` for them, run from a scratch file outside the repository; every hypothesis you had to add and why; and for anything stuck, the file, the exact goal state and what you tried.
