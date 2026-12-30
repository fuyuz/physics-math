module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.ZMod.Basic

/-!
# The unit step on a torus

The neighbouring site of `x` in the direction `i` on the discrete torus `(ZMod L)^d` is
`x + torusStep i`. Pure mathematics; no physical assumption is used.

## Main definitions
- `torusStep i`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

variable {d L : ℕ}

/-- The unit step in the direction `i`. -/
def torusStep (i : Fin d) : Fin d → ZMod L := Pi.single i 1

end PhysicsMath.Mathematics
