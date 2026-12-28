module

public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The integral of `1 / (a - b cos θ)` over a period

Pure analysis; no physical assumption is used. The integrand is, up to a factor, the Poisson kernel
of the unit disc.

## Main results
- `integral_one_div_sub_mul_cos`: `∫ θ in 0..2π, 1/(a - b cos θ) = 2π/√(a² - b²)` for `|b| < a`
- `integral_one_div_sub_mul_sin`: the same with `sin`
-/

@[expose] public section

open Real MeasureTheory Set Metric

namespace PhysicsMath.Mathematics

/-- The Poisson integral of the constant `1`. -/
private theorem integral_poisson {r : ℝ} (hr : |r| < 1) :
    ∫ θ in (0 : ℝ)..2 * π, (1 - r ^ 2) / (1 - 2 * r * cos θ + r ^ 2) = 2 * π := by
  have hw : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact hr
  have h := DiffContOnCl.circleAverage_poissonKernel_smul (f := fun _ : ℂ => (1 : ℝ) • (1 : ℂ))
    (c := (0 : ℂ)) (R := 1) (w := (r : ℂ)) diffContOnCl_const hw
  have hk : ∀ θ : ℝ, poissonKernel 0 (r : ℂ) (circleMap 0 1 θ)
      = (1 - r ^ 2) / (1 - 2 * r * cos θ + r ^ 2) := fun θ => by
    have h1 : ‖circleMap 0 1 θ‖ = 1 := by simp
    have h2 : ‖circleMap 0 1 θ - (r : ℂ)‖ ^ 2 = 1 - 2 * r * cos θ + r ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [circleMap_zero, Complex.ofReal_one, one_mul, Complex.sub_re, Complex.sub_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.ofReal_re,
        Complex.ofReal_im, sub_zero]
      linear_combination sin_sq_add_cos_sq θ
    rw [poissonKernel_def, sub_zero, sub_zero, h1, h2, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, one_pow]
  have h' : circleAverage (poissonKernel 0 (r : ℂ) • fun _ : ℂ => (1 : ℂ)) 0 1 = 1 := by
    simpa using h
  rw [circleAverage_def] at h'
  simp only [Pi.smul_apply', hk] at h'
  rw [intervalIntegral.integral_smul_const, smul_smul] at h'
  have h'' := congrArg Complex.re h'
  rw [Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one] at h''
  have h2π : (2 * π) ≠ 0 := by positivity
  field_simp at h''
  linear_combination h''

/-- **`∫ θ in 0..2π, 1/(a - b cos θ) = 2π/√(a² - b²)`** for `|b| < a`. -/
theorem integral_one_div_sub_mul_cos {a b : ℝ} (h : |b| < a) :
    ∫ θ in (0 : ℝ)..2 * π, 1 / (a - b * cos θ) = 2 * π / √(a ^ 2 - b ^ 2) := by
  have ha : 0 < a := (abs_nonneg b).trans_lt h
  have hd : 0 < a ^ 2 - b ^ 2 := by
    have h2 := (abs_lt.mp h)
    nlinarith
  set s := √(a ^ 2 - b ^ 2) with hs
  have hs0 : 0 < s := sqrt_pos.mpr hd
  have hs2 : s ^ 2 = a ^ 2 - b ^ 2 := sq_sqrt hd.le
  have has : 0 < a + s := by positivity
  set r := b / (a + s) with hr
  have hr1 : |r| < 1 := by
    rw [hr, abs_div, abs_of_pos has, div_lt_one has]
    linarith
  have h1 : 1 - r ^ 2 = 2 * s / (a + s) := by
    rw [hr]
    field_simp
    linear_combination -hs2
  have h2 : ∀ θ, 1 - 2 * r * cos θ + r ^ 2 = 2 * (a - b * cos θ) / (a + s) := fun θ => by
    rw [hr]
    field_simp
    linear_combination hs2
  have h3 : ∀ θ, (1 - r ^ 2) / (1 - 2 * r * cos θ + r ^ 2) = s * (1 / (a - b * cos θ)) :=
    fun θ => by
      have : 0 < a - b * cos θ := by
        have : |b * cos θ| ≤ |b| := by
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg b) (abs_cos_le_one θ)
        linarith [le_abs_self (b * cos θ)]
      rw [h1, h2]
      field_simp
  have h4 := integral_poisson hr1
  simp only [h3] at h4
  rw [intervalIntegral.integral_const_mul] at h4
  rw [eq_div_iff hs0.ne', mul_comm]
  exact h4

/-- **`∫ θ in 0..2π, 1/(a - b sin θ) = 2π/√(a² - b²)`** for `|b| < a`. -/
theorem integral_one_div_sub_mul_sin {a b : ℝ} (h : |b| < a) :
    ∫ θ in (0 : ℝ)..2 * π, 1 / (a - b * sin θ) = 2 * π / √(a ^ 2 - b ^ 2) := by
  have hp : Function.Periodic (fun θ => 1 / (a - b * sin θ)) (2 * π) := fun θ => by
    simp only [sin_add_two_pi]
  have h1 : ∫ θ in (0 : ℝ)..2 * π, 1 / (a - b * cos θ)
      = ∫ θ in (0 : ℝ)..2 * π, 1 / (a - b * sin (θ + π / 2)) := by
    simp only [sin_add_pi_div_two]
  have h2 := intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * π)
    (fun θ => 1 / (a - b * sin θ)) (π / 2)
  have h3 := hp.intervalIntegral_add_eq (0 + π / 2) 0
  rw [← integral_one_div_sub_mul_cos h, h1, h2,
    show 2 * π + π / 2 = 0 + π / 2 + 2 * π by ring, h3, zero_add]

end PhysicsMath.Mathematics
