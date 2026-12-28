module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The unit vectors of the coordinate axes of three-dimensional space

Pure linear algebra; no physical assumption is used.

## Main definitions
- `unitVec i`: the `i`-th vector of the standard orthonormal basis of `ℝ³`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

/-- The unit vector of the `i`-th coordinate axis. -/
noncomputable abbrev unitVec (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1

theorem norm_unitVec (i : Fin 3) : ‖unitVec i‖ = 1 := by simp

end PhysicsMath.Mathematics
