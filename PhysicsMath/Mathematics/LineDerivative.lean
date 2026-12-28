module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Derivatives along a line in the plane

Pure analysis; no physical assumption is used.

## Main results
- `hasDerivAt_line`: `t ↦ f (q + t e)` has the derivative `fderiv ℝ f q e` at `0`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

/-- The derivative in the direction `e` is the derivative along the line through `q`. -/
theorem hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × ℝ → E}
    {q : ℝ × ℝ} (hf : DifferentiableAt ℝ f q) (e : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ => f (q + t • e)) (fderiv ℝ f q e) 0 :=
  hf.hasFDerivAt.hasLineDerivAt e

end PhysicsMath.Mathematics
