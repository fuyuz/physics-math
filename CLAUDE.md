# physics-math

Read `README.md` first: its principles and layout rules are binding.

## Rules

- Depend on Mathlib only. Do not use or copy code from Physlib / PhysLean or other physics libraries.
- Write everything in the repository in English: documentation, comments and commit messages.
- Never use `axiom`, `sorry`, `admit` or `native_decide`, and never turn off `warningAsError`.
- Put physical assumptions only in the `Postulates.lean` of a theory (see "Postulates" in `README.md`). Everything else is a definition or a theorem. If a result seems to need another assumption, report it instead of adding it.
- Never weaken a statement, or add a hypothesis that amounts to the conclusion, to make a proof go through. Report the problem instead.
- Do not change the Lean or Mathlib version as part of other work.

## File format

Follow `PhysicsMath/ClassicalMechanics/Newtonian/Energy.lean`: `module`, then `public import` lines, a `/-! ... -/` header (title, physical assumptions, main results, references), `@[expose] public section`, and the namespace. Every definition, structure field with physical meaning, and main theorem has a docstring.

Import the Mathlib files you use directly. "The environment does not contain `HasFDerivAtFilter.foo`" for a call like `h.foo` with `h : HasDerivAt ..` usually means that the file defining `HasDerivAt.foo` is not imported.

## Working in a worktree

`.lake` is not tracked, so a new worktree has no Mathlib build. Clone it from the main checkout instead of downloading it again. Use `/bin/cp`, because a GNU `cp` on the `PATH` does not support `-c` (copy-on-write):

```sh
/bin/cp -cR /path/to/main/checkout/.lake .lake
```

If `lake build` starts to build or download Mathlib, the clone is missing: stop it and clone again.

Do not commit `PhysicsMath.lean` from a worktree. `lake build` checks every file without it, and it is regenerated with `mise run sync` after merging.
