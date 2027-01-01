module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Time integrals of Gaussians with an inverse power of the time

`∫₀^∞ e^{-r/(4s)} s⁻² ds = 4/r` and `∫₀^∞ e^{-r/(4s)} s⁻³ ds = 16/r²` for `r > 0`. Pure analysis;
no physical assumption is used.

## Main results
- `integral_exp_neg_div_div_sq`, `integral_exp_neg_div_div_cube`
-/

@[expose] public section

open Real MeasureTheory Set

namespace PhysicsMath.Mathematics

variable {r : ℝ}

/-- The substitution `u = 1/s` in an integral over `(0, ∞)`. -/
private theorem integral_Ioi_inv_subst (g : ℝ → ℝ) :
    ∫ s in Ioi (0 : ℝ), g s⁻¹ / s ^ 2 = ∫ u in Ioi (0 : ℝ), g u := by
  rw [← integral_comp_rpow_Ioi g (p := -1) (by norm_num)]
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => ?_
  have h2 : s ^ ((-1 : ℝ) - 1) = (s ^ 2)⁻¹ := by
    rw [show (-1 : ℝ) - 1 = -((2 : ℕ) : ℝ) by norm_num, rpow_neg hs.le, rpow_natCast]
  simp only [h2, rpow_neg_one, abs_neg, abs_one, one_mul, smul_eq_mul, div_eq_inv_mul]

private theorem integral_pow_mul_exp_neg (hr : 0 < r) (n : ℕ) :
    ∫ u in Ioi (0 : ℝ), u ^ n * exp (-(r / 4 * u)) = (4 / r) ^ (n + 1) * n.factorial := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := n + 1) (r := r / 4) (by positivity)
    (by positivity)
  rw [add_sub_cancel_right, Gamma_nat_eq_factorial, one_div_div,
    show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, rpow_natCast] at h
  simpa only [rpow_natCast] using h

/-- `∫₀^∞ e^{-r/(4s)} s⁻² ds = 4/r`. -/
theorem integral_exp_neg_div_div_sq (hr : 0 < r) :
    ∫ s in Ioi (0 : ℝ), exp (-r / (4 * s)) / s ^ 2 = 4 / r := by
  have h := integral_pow_mul_exp_neg hr 0
  simp only [pow_zero, one_mul, zero_add, pow_one, Nat.factorial_zero, Nat.cast_one,
    mul_one] at h
  rw [← h, ← integral_Ioi_inv_subst fun u => exp (-(r / 4 * u))]
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => ?_
  have := hs.ne'
  have he : -r / (4 * s) = -(r / 4 * s⁻¹) := by field_simp
  simp only [he]

/-- `∫₀^∞ e^{-r/(4s)} s⁻³ ds = 16/r²`. -/
theorem integral_exp_neg_div_div_cube (hr : 0 < r) :
    ∫ s in Ioi (0 : ℝ), exp (-r / (4 * s)) / s ^ 3 = 16 / r ^ 2 := by
  have h := integral_pow_mul_exp_neg hr 1
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one] at h
  rw [show 16 / r ^ 2 = (4 / r) ^ (1 + 1) by ring, ← h,
    ← integral_Ioi_inv_subst fun u => u * exp (-(r / 4 * u))]
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => ?_
  have := hs.ne'
  have he : -r / (4 * s) = -(r / 4 * s⁻¹) := by field_simp
  simp only [he]
  field_simp

end PhysicsMath.Mathematics
