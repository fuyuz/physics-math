module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The derivative of the norm of a real inner product space

Away from `0` the norm has the derivative `w ↦ ⟨v/‖v‖, w⟩`. Pure analysis; no physical assumption
is used.

## Main results
- `hasFDerivAt_norm_of_ne_zero`
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The derivative of the norm away from `0`. -/
theorem hasFDerivAt_norm_of_ne_zero {v : E} (hv : v ≠ 0) :
    HasFDerivAt (fun w : E => ‖w‖) (‖v‖⁻¹ • innerSL ℝ v) v := by
  have h := ((hasStrictFDerivAt_norm_sq v).hasFDerivAt).sqrt
    (pow_ne_zero 2 (norm_ne_zero_iff.2 hv))
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  refine h.congr_fderiv ?_
  ext w
  simp only [one_div, mul_inv, smul_apply, coe_innerSL_apply, nsmul_eq_mul, Nat.cast_ofNat,
    smul_eq_mul]
  ring

end PhysicsMath.Mathematics
