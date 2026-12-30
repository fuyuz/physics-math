module

public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Seconds of arc

The unit in which the small angles of the classical tests are quoted. No physical assumptions.

## Main definitions
- `arcseconds a`: the angle `a` (in radians) in seconds of arc
-/

@[expose] public section

namespace PhysicsMath.Relativity.ClassicalTests

/-- An angle in seconds of arc. -/
noncomputable def arcseconds (a : ℝ) : ℝ := a * (180 / Real.pi) * 3600

end PhysicsMath.Relativity.ClassicalTests
