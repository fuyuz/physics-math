module

public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The second moment of a Gaussian

## Main results
- `integral_sq_mul_exp_neg_mul_sq`: `∫ y² exp (-b y²) dy = √(π/b)/(2b)` for `b > 0`
- `integrable_sq_mul_exp_neg_mul_sq`
-/

@[expose] public section

open Real MeasureTheory Set

namespace PhysicsMath.Mathematics

/-- `y² exp (-b y²)` is integrable for `b > 0`. -/
theorem integrable_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    Integrable fun y : ℝ => y ^ 2 * exp (-b * y ^ 2) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)
  simpa only [rpow_two] using h

/-- `∫ y² exp (-b y²) dy = √(π/b)/(2b)` for `b > 0`. -/
theorem integral_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ y : ℝ, y ^ 2 * exp (-b * y ^ 2) = √(π / b) / (2 * b) := by
  have h := integral_comp_abs (f := fun y => y ^ 2 * exp (-b * y ^ 2))
  simp only [sq_abs] at h
  have h1 := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) two_pos (by norm_num) hb
  simp only [rpow_two] at h1
  have hG : Gamma ((2 + 1) / 2) = √π / 2 := by
    rw [show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
      Gamma_one_half_eq]
    ring
  have hpow : b ^ (-(2 + 1) / 2 : ℝ) = (b * √b)⁻¹ := by
    rw [show (-(2 + 1) / 2 : ℝ) = -(1 + 1 / 2) by norm_num, rpow_neg hb.le, rpow_add hb, rpow_one,
      ← sqrt_eq_rpow]
  rw [h, h1, hG, hpow, sqrt_div pi_pos.le]
  have := (sqrt_pos.mpr hb).ne'
  have := hb.ne'
  field_simp

end PhysicsMath.Mathematics
