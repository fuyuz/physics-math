module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# A damped cosine series with a logarithmic sum

`∑_{n ≥ 1} (e^{-an}/n)(1 - cos nθ) = ½ log(1 + sin²(θ/2)/sinh²(a/2))` for `a > 0`, and the limit of
`sin(πx/L)/sinh(πα/L)` as `L → ∞`. Pure analysis; no physical assumption is used.

## Main results
- `hasSum_exp_div_mul_one_sub_cos`
- `tendsto_sin_div_sinh_atTop`
-/

@[expose] public section

open Real Filter
open scoped Topology

namespace PhysicsMath.Mathematics

/-- `∑ (e^{-an}/n)(1 - cos nθ) = ½ log(1 + sin²(θ/2)/sinh²(a/2))`; the term `n = 0` is `0`. -/
theorem hasSum_exp_div_mul_one_sub_cos {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    HasSum (fun n : ℕ => exp (-(a * n)) / n * (1 - cos (n * θ)))
      (1 / 2 * log (1 + sin (θ / 2) ^ 2 / sinh (a / 2) ^ 2)) := by
  set r := exp (-a) with hr
  have hr0 : 0 < r := exp_pos _
  have hr1 : r < 1 := by rw [hr, exp_lt_one_iff]; linarith
  set z : ℂ := r * Complex.exp (θ * Complex.I) with hz
  have hzn : ‖z‖ < 1 := by
    rw [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_eq_abs,
      abs_of_pos hr0]
    exact hr1
  have hrn : ‖(r : ℂ)‖ < 1 := by rwa [Complex.norm_real, norm_eq_abs, abs_of_pos hr0]
  have h := Complex.hasSum_re ((Complex.hasSum_taylorSeries_neg_log hrn).sub
    (Complex.hasSum_taylorSeries_neg_log hzn))
  have hterm : ∀ n : ℕ, ((r : ℂ) ^ n / n - z ^ n / n).re
      = exp (-(a * n)) / n * (1 - cos (n * θ)) := by
    intro n
    have e1 : (r : ℂ) ^ n = (exp (-(a * n)) : ℝ) := by
      rw [← Complex.ofReal_pow, hr, ← exp_natCast_mul]
      congr 2
      ring
    have e2 : z ^ n = (exp (-(a * n)) : ℝ) * Complex.exp (((n * θ : ℝ) : ℂ) * Complex.I) := by
      rw [hz, mul_pow, e1, ← Complex.exp_natCast_mul]
      push_cast
      ring_nf
    rw [e1, e2, Complex.sub_re, Complex.div_natCast_re, Complex.div_natCast_re,
      Complex.ofReal_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    ring
  have hsinh : 0 < sinh (a / 2) := sinh_pos_iff.2 (by positivity)
  have hnorm : ‖1 - z‖ ^ 2 = (1 - r) ^ 2 * (1 + sin (θ / 2) ^ 2 / sinh (a / 2) ^ 2) := by
    have h4 : (1 - r) ^ 2 = 4 * r * sinh (a / 2) ^ 2 := by
      have e1 : r = exp (-(a / 2)) * exp (-(a / 2)) := by
        rw [hr, ← exp_add]
        ring_nf
      have e2 : exp (a / 2) * exp (-(a / 2)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
      rw [sinh_eq, e1]
      linear_combination
        -(exp (a / 2) * exp (-(a / 2)) + 1 - 2 * exp (-(a / 2)) * exp (-(a / 2))) * e2
    have hcos : cos θ = 1 - 2 * sin (θ / 2) ^ 2 := by
      have h := cos_two_mul' (θ / 2)
      rw [mul_div_cancel₀ θ two_ne_zero, cos_sq'] at h
      rw [h]
      ring
    have hre : (1 - z).re = 1 - r * cos θ := by
      rw [hz, Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have him : (1 - z).im = -(r * sin θ) := by
      rw [hz, Complex.sub_im, Complex.one_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im,
        zero_sub]
    have hs := sin_sq_add_cos_sq θ
    have hsn : sinh (a / 2) ≠ 0 := hsinh.ne'
    have e : (1 - r) ^ 2 * (1 + sin (θ / 2) ^ 2 / sinh (a / 2) ^ 2)
        = (1 - r) ^ 2 + 4 * r * sin (θ / 2) ^ 2 := by
      rw [mul_add, mul_one, h4]
      field_simp
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him, e]
    rw [hcos] at hs ⊢
    linear_combination r ^ 2 * hs
  have hval : (-Complex.log (1 - r) - -Complex.log (1 - z)).re
      = 1 / 2 * log (1 + sin (θ / 2) ^ 2 / sinh (a / 2) ^ 2) := by
    have h1r : ‖(1 : ℂ) - r‖ = 1 - r := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, norm_eq_abs,
        abs_of_pos (by linarith)]
    have hQ : 0 < 1 + sin (θ / 2) ^ 2 / sinh (a / 2) ^ 2 := by positivity
    have h2 : log (‖1 - z‖ ^ 2)
        = log ((1 - r) ^ 2) + log (1 + sin (θ / 2) ^ 2 / sinh (a / 2) ^ 2) := by
      rw [hnorm, log_mul (pow_ne_zero 2 (by linarith : (1 : ℝ) - r ≠ 0)) hQ.ne']
    rw [log_pow, log_pow] at h2
    rw [sub_neg_eq_add, Complex.add_re, Complex.neg_re, Complex.log_re, Complex.log_re, h1r]
    push_cast at h2
    linarith
  rw [hval] at h
  exact h.congr_fun fun n => (hterm n).symm

/-- `sin(πx/L)/sinh(πα/L) → x/α` as `L → ∞`. -/
theorem tendsto_sin_div_sinh_atTop (x : ℝ) {α : ℝ} (hα : α ≠ 0) :
    Tendsto (fun L : ℝ => sin (π * x / L) / sinh (π * α / L)) atTop (𝓝 (x / α)) := by
  have h1 : HasDerivAt (fun t => sin (π * x * t)) (π * x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (π * x)).sin
  have h2 : HasDerivAt (fun t => sinh (π * α * t)) (π * α) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (π * α)).sinh
  have h := h1.tendsto_slope_zero.div h2.tendsto_slope_zero (mul_ne_zero pi_ne_zero hα)
  rw [mul_div_mul_left _ _ pi_ne_zero] at h
  have hinv : Tendsto (fun L : ℝ => L⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.mono_right (nhdsGT_le_nhdsNE 0)
  refine (h.comp hinv).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with L hL
  simp only [Function.comp_apply, Pi.div_apply, zero_add, mul_zero, sin_zero, sinh_zero, sub_zero,
    smul_eq_mul, inv_inv, ← div_eq_mul_inv]
  exact mul_div_mul_left _ _ hL

end PhysicsMath.Mathematics
