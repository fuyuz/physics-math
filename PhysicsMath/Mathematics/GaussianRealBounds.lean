module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Bounds for a standard Gaussian variable

A lower bound for the probability of a large value, a bound for the mean of the absolute value,
the exponential moment of the square, and the integrability of `log cosh`. Pure probability
theory; no physical assumption is used.

## Main results
- `exp_div_le_gaussianReal_Ici`: `P(g ≥ u) ≥ exp (-(u + 1)² / 2) / √(2π)` for `u ≥ 0`
- `integral_abs_gaussianReal_le_one`: `E |g| ≤ 1`
- `integral_exp_mul_sq_gaussianReal`: `E exp (b g² / 2) = 1 / √(1 - b)` for `b < 1`
- `integrable_log_cosh`, `log_cosh_le_abs`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real

namespace PhysicsMath.Mathematics

/-- `P(g ≥ u) ≥ exp (-(u + 1)² / 2) / √(2π)` for a standard Gaussian `g` and `u ≥ 0`. -/
theorem exp_div_le_gaussianReal_Ici {u : ℝ} (hu : 0 ≤ u) :
    exp (-(u + 1) ^ 2 / 2) / √(2 * π) ≤ (gaussianReal 0 1).real (Set.Ici u) := by
  refine le_trans ?_ (measureReal_mono (μ := gaussianReal 0 1)
    (show Set.Icc u (u + 1) ⊆ Set.Ici u from fun _ hx => hx.1))
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg _ _ x)]
  have h : ∀ x ∈ Set.Icc u (u + 1),
      exp (-(u + 1) ^ 2 / 2) / √(2 * π) ≤ gaussianPDFReal 0 1 x := by
    intro x hx
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
    have := pow_le_pow_left₀ (hu.trans hx.1) hx.2 2
    linarith
  have := setIntegral_ge_of_const_le_real (μ := volume) measurableSet_Icc (by simp) h
    (integrable_gaussianPDFReal 0 1).integrableOn
  rwa [volume_real_Icc_of_le (by linarith), add_sub_cancel_left, mul_one] at this

/-- `E |g| ≤ 1` for a standard Gaussian `g`. -/
theorem integral_abs_gaussianReal_le_one : ∫ x, |x| ∂gaussianReal 0 1 ≤ 1 := by
  have h2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have h1 : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal 1).integrable (by norm_num)).abs
  have hsq : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have h := variance_of_integral_eq_zero (μ := gaussianReal 0 1) (X := fun x => x)
      aemeasurable_id integral_id_gaussianReal
    rw [variance_fun_id_gaussianReal] at h
    simpa using h.symm
  have hle : ∀ x : ℝ, |x| ≤ (x ^ 2 + 1) / 2 := fun x => by
    have := two_mul_le_add_sq |x| 1
    rw [sq_abs] at this
    linarith
  have h3 : Integrable (fun x : ℝ => (x ^ 2 + 1) / 2) (gaussianReal 0 1) :=
    (h2.add (integrable_const 1)).div_const 2
  refine (integral_mono h1 h3 hle).trans_eq ?_
  rw [integral_div, integral_add h2 (integrable_const 1), hsq]
  norm_num

/-- `E exp (b g² / 2) = 1 / √(1 - b)` for a standard Gaussian `g` and `b < 1`. -/
theorem integral_exp_mul_sq_gaussianReal {b : ℝ} (hb : b < 1) :
    ∫ x, exp (b * x ^ 2 / 2) ∂gaussianReal 0 1 = (√(1 - b))⁻¹ := by
  have hb' : 0 < 1 - b := sub_pos.2 hb
  have e : ∀ x : ℝ, gaussianPDFReal 0 1 x • exp (b * x ^ 2 / 2)
      = (√(2 * π))⁻¹ * exp (-((1 - b) / 2) * x ^ 2) := fun x => by
    rw [gaussianPDFReal_def, smul_eq_mul]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← exp_add]
    ring_nf
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [e]
  rw [integral_const_mul, integral_gaussian]
  have h2 : π / ((1 - b) / 2) = 2 * π / (1 - b) := by field_simp
  rw [h2, sqrt_div (by positivity)]
  have : √(2 * π) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
  field_simp

/-! ### The logarithm of the hyperbolic cosine -/

theorem log_cosh_nonneg (x : ℝ) : 0 ≤ log (cosh x) := log_nonneg (one_le_cosh x)

theorem log_cosh_le_abs (x : ℝ) : log (cosh x) ≤ |x| := by
  rw [log_le_iff_le_exp (cosh_pos x), ← cosh_abs, cosh_eq]
  have : exp (-|x|) ≤ exp |x| := exp_le_exp.2 (by linarith [abs_nonneg x])
  linarith

theorem integrable_log_cosh (a h : ℝ) :
    Integrable (fun z => log (cosh (a * z + h))) (gaussianReal 0 1) := by
  have hz : Integrable (fun z : ℝ => |z|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal 1).integrable (by norm_num)).abs
  refine ((hz.const_mul |a|).add (integrable_const |h|)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun z => ?_)
  rw [norm_of_nonneg (log_cosh_nonneg _), Pi.add_apply, ← abs_mul]
  exact (log_cosh_le_abs _).trans (abs_add_le _ _)

end PhysicsMath.Mathematics
