module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# The cross product on three-dimensional Euclidean space

Mathlib's `crossProduct` is defined on `Fin 3 → ℝ`; this is the same operation on
`EuclideanSpace ℝ (Fin 3)`. Pure linear algebra; no physical assumption is used.

## Main definitions
- `cross`
-/

@[expose] public section

open Matrix

namespace PhysicsMath.Mathematics

/-- The cross product on three-dimensional Euclidean space. -/
noncomputable def cross (a b : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (crossProduct a.ofLp b.ofLp)

end PhysicsMath.Mathematics
