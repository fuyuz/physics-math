module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integrals of powers of `1/(1 + sin t)` from `0` to `π/2`

## Main results
- `integral_inv_one_add_sin`: `∫ dt/(1 + sin t) = 1`
- `integral_inv_one_add_sin_sq`: `∫ dt/(1 + sin t)² = 2/3`
-/

@[expose] public section

open Real Set intervalIntegral

namespace PhysicsMath.Mathematics

private theorem one_add_sin_pos {t : ℝ} (ht : t ∈ uIcc 0 (π / 2)) : 0 < 1 + sin t := by
  rw [uIcc_of_le (by positivity)] at ht
  have := sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans (by linarith [pi_pos]))
  linarith

theorem integral_inv_one_add_sin : ∫ t in (0 : ℝ)..(π / 2), (1 + sin t)⁻¹ = 1 := by
  have hd : ∀ t ∈ uIcc 0 (π / 2),
      HasDerivAt (fun t => -cos t / (1 + sin t)) (1 + sin t)⁻¹ t := fun t ht => by
    have h0 := (one_add_sin_pos ht).ne'
    refine ((hasDerivAt_cos t).neg.fun_div ((hasDerivAt_sin t).const_add 1) h0).congr_deriv ?_
    have e : - -sin t * (1 + sin t) - (-cos t) * cos t = 1 + sin t := by
      linear_combination sin_sq_add_cos_sq t
    simp only [Pi.neg_apply]
    rw [e, sq, div_mul_cancel_left₀ h0]
  rw [integral_eq_sub_of_hasDerivAt hd]
  · simp
  · refine ContinuousOn.intervalIntegrable ?_
    exact (continuousOn_const.add continuousOn_sin).inv₀ fun t ht => (one_add_sin_pos ht).ne'

theorem integral_inv_one_add_sin_sq :
    ∫ t in (0 : ℝ)..(π / 2), (1 + sin t)⁻¹ ^ 2 = 2 / 3 := by
  have hd : ∀ t ∈ uIcc 0 (π / 2),
      HasDerivAt (fun t => -(cos t * (2 + sin t)) / (3 * (1 + sin t) ^ 2))
        ((1 + sin t)⁻¹ ^ 2) t := fun t ht => by
    have h0 := (one_add_sin_pos ht).ne'
    refine ((((hasDerivAt_cos t).fun_mul ((hasDerivAt_sin t).const_add 2)).neg).fun_div
      ((((hasDerivAt_sin t).const_add 1).fun_pow 2).const_mul 3)
      (mul_ne_zero three_ne_zero (pow_ne_zero 2 h0))).congr_deriv ?_
    have hc : cos t ^ 2 = 1 - sin t ^ 2 := cos_sq' t
    simp only [Pi.neg_apply]
    push_cast
    field_simp
    linear_combination (sin t + 3) * hc
  rw [integral_eq_sub_of_hasDerivAt hd]
  · simp
    norm_num
  · refine ContinuousOn.intervalIntegrable ?_
    exact ((continuousOn_const.add continuousOn_sin).inv₀ fun t ht =>
      (one_add_sin_pos ht).ne').pow 2

end PhysicsMath.Mathematics
