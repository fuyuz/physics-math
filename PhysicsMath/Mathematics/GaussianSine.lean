module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The sine transform of `e^{-αt²}/t`

For `α > 0` the function `gaussianSine α ω = (2/π) ∫_0^∞ e^{-αt²} sin(ω t)/t dt` is a smoothed
sign function: it is the error function `erf(ω / (2√α))`. This file proves only what is needed
about it: it is the integral of a Gaussian, and it tends to `1` with an error `≤ e^{-ω²/(4α)}`.
No physical assumption is made.

## Main definitions
- `gaussianSine α ω`

## Main results
- `gaussianSine_eq_integral`: `gaussianSine α ω = ∫_0^ω e^{-x²/(4α)} / √(πα) dx`
- `one_sub_gaussianSine_nonneg`, `one_sub_gaussianSine_le`: `0 ≤ 1 - S(ω) ≤ e^{-ω²/(4α)}` for
  `ω ≥ 0`
- `integral_Ioi_exp_neg_mul_sq_div_le`: `∫_T^∞ e^{-αt²}/t dt ≤ e^{-αT²}/(2αT²)`
-/

@[expose] public section

open MeasureTheory Set Real Filter
open scoped Topology

namespace PhysicsMath.Mathematics

/-- The sine transform `(2/π) ∫_0^∞ e^{-αt²} sin(ω t)/t dt`. -/
noncomputable def gaussianSine (α ω : ℝ) : ℝ :=
  2 / π * ∫ t in Ioi (0 : ℝ), exp (-α * t ^ 2) * (sin (ω * t) / t)

variable {α : ℝ}

/-- `|sin(ω t)/t| ≤ |ω|`. -/
theorem abs_sin_mul_div_le (ω t : ℝ) : |sin (ω * t) / t| ≤ |ω| := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rw [abs_div, div_le_iff₀ (abs_pos.2 ht), ← abs_mul]
  exact abs_sin_le_abs

/-- The integrand of `gaussianSine` is integrable. -/
theorem integrableOn_gaussianSine (hα : 0 < α) (ω : ℝ) :
    IntegrableOn (fun t => exp (-α * t ^ 2) * (sin (ω * t) / t)) (Ioi 0) := by
  refine Integrable.mono' (((integrable_exp_neg_mul_sq hα).mul_const |ω|).integrableOn)
    (by fun_prop : Measurable fun t => exp (-α * t ^ 2) * (sin (ω * t) / t)).aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  rw [norm_mul, norm_of_nonneg (exp_pos _).le, norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (abs_sin_mul_div_le ω t) (exp_pos _).le

/-- The cosine transform of a Gaussian on the half line. -/
theorem integral_Ioi_exp_neg_mul_sq_mul_cos (hα : 0 < α) (ω : ℝ) :
    ∫ t in Ioi (0 : ℝ), exp (-α * t ^ 2) * cos (ω * t)
      = √(π / α) / 2 * exp (-ω ^ 2 / (4 * α)) := by
  have hb : 0 < (α : ℂ).re := by simpa using hα
  have hF := fourierIntegral_gaussian hb (ω : ℂ)
  have hint : Integrable fun x : ℝ =>
      Complex.exp (Complex.I * ω * x) * Complex.exp (-α * x ^ 2) := by
    refine Integrable.mono' (integrable_exp_neg_mul_sq hα)
      (by fun_prop : Continuous fun x : ℝ =>
        Complex.exp (Complex.I * ω * x) * Complex.exp (-α * x ^ 2)).aestronglyMeasurable
      (ae_of_all _ fun x => le_of_eq ?_)
    rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
    simp [← Complex.ofReal_pow]
  have hre : ∫ x : ℝ, exp (-α * x ^ 2) * cos (ω * x)
      = √(π / α) * exp (-ω ^ 2 / (4 * α)) := by
    have h := congrArg Complex.re hF
    rw [← RCLike.re_eq_complex_re, ← integral_re hint] at h
    have h1 : ∀ x : ℝ, RCLike.re (Complex.exp (Complex.I * ω * x) * Complex.exp (-α * x ^ 2))
        = exp (-α * x ^ 2) * cos (ω * x) := by
      intro x
      have e1 : Complex.I * ω * x = ((ω * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have e2 : -(α : ℂ) * x ^ 2 = ((-α * x ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [e1, e2, ← Complex.ofReal_exp, RCLike.re_eq_complex_re, Complex.re_mul_ofReal,
        Complex.exp_ofReal_mul_I_re, mul_comm]
    simp only [h1] at h
    rw [h]
    have e3 : ((π : ℂ) / α) ^ (1 / 2 : ℂ) = ((√(π / α) : ℝ) : ℂ) := by
      rw [sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
      push_cast
      rfl
    have e4 : -(ω : ℂ) ^ 2 / (4 * α) = ((-ω ^ 2 / (4 * α) : ℝ) : ℂ) := by push_cast; ring
    rw [e3, e4, ← Complex.ofReal_exp, RCLike.re_eq_complex_re, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  have habs : ∫ x : ℝ, exp (-α * |x| ^ 2) * cos (ω * |x|)
      = ∫ x : ℝ, exp (-α * x ^ 2) * cos (ω * x) := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    rcases abs_choice x with h | h <;> simp [h]
  rw [integral_comp_abs (f := fun x => exp (-α * x ^ 2) * cos (ω * x)), hre] at habs
  linarith

/-- The derivative of `gaussianSine` in `ω` is a Gaussian. -/
theorem hasDerivAt_gaussianSine (hα : 0 < α) (ω : ℝ) :
    HasDerivAt (gaussianSine α) (exp (-ω ^ 2 / (4 * α)) / √(π * α)) ω := by
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun w t => exp (-α * t ^ 2) * (sin (w * t) / t))
    (F' := fun w t => exp (-α * t ^ 2) * cos (w * t))
    (bound := fun t => exp (-α * t ^ 2)) (x₀ := ω) (s := univ) univ_mem
    (Eventually.of_forall fun w =>
      (by fun_prop : Measurable fun t => exp (-α * t ^ 2) * (sin (w * t) / t)).aestronglyMeasurable)
    (integrableOn_gaussianSine hα ω)
    (by fun_prop : Continuous fun t => exp (-α * t ^ 2) * cos (ω * t)).aestronglyMeasurable
    (ae_of_all _ fun t w _ => by
      rw [norm_mul, norm_of_nonneg (exp_pos _).le, norm_eq_abs]
      exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _))
    (integrable_exp_neg_mul_sq hα).integrableOn
    (by
      refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht w _ => ?_)
      have ht0 : t ≠ 0 := (mem_Ioi.1 ht).ne'
      refine ((((hasDerivAt_id w).mul_const t).sin.div_const t).const_mul _).congr_deriv ?_
      rw [id_eq, one_mul, mul_div_cancel_right₀ _ ht0])).2
  refine (h.const_mul (2 / π)).congr_deriv ?_
  rw [integral_Ioi_exp_neg_mul_sq_mul_cos hα]
  have h1 : √(π * α) ≠ 0 := (sqrt_pos.2 (mul_pos pi_pos hα)).ne'
  have h2 : √(π / α) / π = 1 / √(π * α) := by
    rw [div_eq_div_iff pi_ne_zero h1, ← sqrt_mul (by positivity), one_mul]
    have : π / α * (π * α) = π ^ 2 := by field_simp
    rw [this, sqrt_sq pi_pos.le]
  calc 2 / π * (√(π / α) / 2 * exp (-ω ^ 2 / (4 * α)))
      = √(π / α) / π * exp (-ω ^ 2 / (4 * α)) := by ring
    _ = exp (-ω ^ 2 / (4 * α)) / √(π * α) := by rw [h2]; ring

/-- `gaussianSine α 0 = 0`. -/
theorem gaussianSine_zero : gaussianSine α 0 = 0 := by
  simp [gaussianSine]

/-- **The sine transform is the integral of a Gaussian** (the error function). -/
theorem gaussianSine_eq_integral (hα : 0 < α) (ω : ℝ) :
    gaussianSine α ω = ∫ x in (0)..ω, exp (-x ^ 2 / (4 * α)) / √(π * α) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_gaussianSine hα x)
    ((by fun_prop : Continuous fun x => exp (-x ^ 2 / (4 * α)) / √(π * α)).intervalIntegrable _ _),
    gaussianSine_zero, sub_zero]

/-- The complement `1 - S(ω)` is the tail of the Gaussian. -/
theorem one_sub_gaussianSine_eq (hα : 0 < α) (ω : ℝ) :
    1 - gaussianSine α ω = (∫ x in Ioi ω, exp (-(1 / (4 * α)) * x ^ 2)) / √(π * α) := by
  have hb : (0 : ℝ) < 1 / (4 * α) := by positivity
  have hg := integrable_exp_neg_mul_sq hb
  have he : (fun x : ℝ => exp (-x ^ 2 / (4 * α)) / √(π * α))
      = fun x => exp (-(1 / (4 * α)) * x ^ 2) / √(π * α) := by
    funext x
    congr 2
    ring
  have h0 : ∫ x in Ioi (0 : ℝ), exp (-(1 / (4 * α)) * x ^ 2) = √(π * α) := by
    rw [integral_gaussian_Ioi]
    have : π / (1 / (4 * α)) = 2 ^ 2 * (π * α) := by field_simp; ring
    rw [this, sqrt_mul (by positivity), sqrt_sq zero_le_two]
    ring
  have h1 : √(π * α) ≠ 0 := (sqrt_pos.2 (mul_pos pi_pos hα)).ne'
  rw [gaussianSine_eq_integral hα, he, intervalIntegral.integral_div,
    ← intervalIntegral.integral_Ioi_sub_Ioi' hg.integrableOn hg.integrableOn, h0, sub_div,
    div_self h1, sub_sub_cancel]

/-- `S(ω) ≤ 1`. -/
theorem one_sub_gaussianSine_nonneg (hα : 0 < α) (ω : ℝ) : 0 ≤ 1 - gaussianSine α ω := by
  rw [one_sub_gaussianSine_eq hα]
  exact div_nonneg (integral_nonneg fun _ => (exp_pos _).le) (sqrt_nonneg _)

/-- **The error bound**: `1 - S(ω) ≤ e^{-ω²/(4α)}` for `ω ≥ 0`. -/
theorem one_sub_gaussianSine_le (hα : 0 < α) {ω : ℝ} (hω : 0 ≤ ω) :
    1 - gaussianSine α ω ≤ exp (-ω ^ 2 / (4 * α)) := by
  have hb : (0 : ℝ) < 1 / (4 * α) := by positivity
  have hg := integrable_exp_neg_mul_sq hb
  have h1 : 0 < √(π * α) := sqrt_pos.2 (mul_pos pi_pos hα)
  have h0 : ∫ x in Ioi (0 : ℝ), exp (-(1 / (4 * α)) * x ^ 2) = √(π * α) := by
    rw [integral_gaussian_Ioi]
    have : π / (1 / (4 * α)) = 2 ^ 2 * (π * α) := by field_simp; ring
    rw [this, sqrt_mul (by positivity), sqrt_sq zero_le_two]
    ring
  rw [one_sub_gaussianSine_eq hα, div_le_iff₀ h1, ← h0, ← integral_const_mul]
  have hshift := (measurePreserving_add_right volume ω).setIntegral_preimage_emb
    (MeasurableEquiv.addRight ω).measurableEmbedding
    (fun x => exp (-(1 / (4 * α)) * x ^ 2)) (Ioi ω)
  have hpre : (fun x => x + ω) ⁻¹' Ioi ω = Ioi 0 := by
    ext x
    simp
  rw [hpre] at hshift
  rw [← hshift]
  refine setIntegral_mono_on (hg.comp_add_right ω).integrableOn (hg.integrableOn.const_mul _)
    measurableSet_Ioi fun x hx => ?_
  rw [← exp_add, exp_le_exp]
  have hx0 : 0 ≤ x * ω := mul_nonneg (le_of_lt hx) hω
  have e : -ω ^ 2 / (4 * α) + -(1 / (4 * α)) * x ^ 2 = -(1 / (4 * α)) * (x ^ 2 + ω ^ 2) := by
    ring
  rw [e]
  exact mul_le_mul_of_nonpos_left (by nlinarith) (neg_nonpos.2 hb.le)

/-- A bound on the tail of `e^{-αt²}/t`. -/
theorem integral_Ioi_exp_neg_mul_sq_div_le (hα : 0 < α) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t => exp (-α * t ^ 2) / t) (Ioi T) ∧
      ∫ t in Ioi T, exp (-α * t ^ 2) / t ≤ exp (-α * T ^ 2) / (2 * α * T ^ 2) := by
  have hmaj : IntegrableOn (fun t : ℝ => t * exp (-α * t ^ 2) / T ^ 2) (Ioi T) :=
    ((integrable_mul_exp_neg_mul_sq hα).div_const _).integrableOn
  have hle : ∀ t ∈ Ioi T, exp (-α * t ^ 2) / t ≤ t * exp (-α * t ^ 2) / T ^ 2 := by
    intro t ht
    have ht0 : 0 < t := hT.trans ht
    rw [div_le_div_iff₀ ht0 (by positivity)]
    have h2 : T ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hT.le (le_of_lt ht) 2
    refine (mul_le_mul_of_nonneg_left h2 (exp_pos _).le).trans_eq ?_
    ring
  have hint : IntegrableOn (fun t => exp (-α * t ^ 2) / t) (Ioi T) := by
    refine Integrable.mono' hmaj
      (by fun_prop : Measurable fun t => exp (-α * t ^ 2) / t).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_))
    rw [norm_of_nonneg (div_nonneg (exp_pos _).le (hT.trans ht).le)]
    exact hle t ht
  refine ⟨hint, (setIntegral_mono_on hint hmaj measurableSet_Ioi hle).trans_eq ?_⟩
  have hF : ∀ t : ℝ,
      HasDerivAt (fun t => -exp (-α * t ^ 2) / (2 * α)) (t * exp (-α * t ^ 2)) t := by
    intro t
    refine (((hasDerivAt_pow 2 t).const_mul (-α)).exp.neg.div_const (2 * α)).congr_deriv ?_
    have := hα.ne'
    push_cast
    field_simp
  have hlim : Tendsto (fun t : ℝ => -exp (-α * t ^ 2) / (2 * α)) atTop (𝓝 (-0 / (2 * α))) := by
    refine (Tendsto.neg ?_).div_const _
    exact tendsto_exp_atBot.comp
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (neg_neg_of_pos hα))
  rw [integral_div, integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hF t)
    (integrable_mul_exp_neg_mul_sq hα).integrableOn hlim]
  field_simp
  ring

end PhysicsMath.Mathematics
