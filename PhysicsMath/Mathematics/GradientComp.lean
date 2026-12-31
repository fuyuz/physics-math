module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import PhysicsMath.Mathematics.RieszReal

/-!
# The gradient of a function of `‖x‖²` or of `⟨e, x⟩`

## Main results
- `hasGradientAt_comp_norm_sq`: `∇ f(‖x‖²) = 2 f'(‖x‖²) x`
- `hasGradientAt_comp_inner`: `∇ f(⟨e, x⟩) = f'(⟨e, x⟩) e`
-/

@[expose] public section

open InnerProductSpace
open scoped RealInnerProductSpace

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The gradient of `f(‖x‖²)`. -/
theorem hasGradientAt_comp_norm_sq {f : ℝ → ℝ} {f' : ℝ} {x : E} (hf : HasDerivAt f f' (‖x‖ ^ 2)) :
    HasGradientAt (fun y => f (‖y‖ ^ 2)) ((2 * f') • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hf.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt).congr_fderiv ?_
  ext v
  simp only [smul_apply, coe_innerSL_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
    toDual_apply_apply, real_inner_smul_left]
  ring

/-- The gradient of `f(⟨e, x⟩)`. -/
theorem hasGradientAt_comp_inner {f : ℝ → ℝ} {f' : ℝ} {e x : E} (hf : HasDerivAt f f' ⟪e, x⟫) :
    HasGradientAt (fun y => f ⟪e, y⟫) (f' • e) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hf.comp_hasFDerivAt x (innerSL ℝ e).hasFDerivAt).congr_fderiv ?_
  ext v
  simp only [smul_apply, coe_innerSL_apply, smul_eq_mul, toDual_apply_apply, real_inner_smul_left]

end PhysicsMath.Mathematics
