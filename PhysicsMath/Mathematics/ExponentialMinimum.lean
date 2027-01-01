module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Probability.Distributions.Exponential

/-!
# Integrals of the minimum of a number and an exponential variable

Pure mathematics; no physical assumption is used.

## Main results
- `expMeasure_Ici`, `lintegral_expMeasure_ite`, `lintegral_expMeasure_min`
- `integral_rate_mul_exp_zero`, `integral_rate_mul_exp_one`, `integral_rate_mul_exp_two`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open Real (exp exp_pos exp_zero)
open scoped ENNReal

namespace PhysicsMath.Mathematics

variable {r : ℝ} (hr : 0 < r)
include hr

/-- The integral of `g` over the part `y < t` of the exponential distribution. -/
theorem lintegral_expMeasure_ite {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ s, 0 ≤ s → 0 ≤ g s)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ y, (if y < t then ENNReal.ofReal (g y) else 0) ∂expMeasure r
      = ENNReal.ofReal (∫ s in 0..t, r * exp (-(r * s)) * g s) := by
  have hm : Measurable (exponentialPDF r) := (measurable_exponentialPDFReal r).ennreal_ofReal
  have h : expMeasure r = volume.withDensity (exponentialPDF r) := rfl
  have hi : Measurable fun y : ℝ => if y < t then ENNReal.ofReal (g y) else 0 :=
    Measurable.ite measurableSet_Iio hg.measurable.ennreal_ofReal measurable_const
  rw [h, lintegral_withDensity_eq_lintegral_mul _ hm hi]
  have e : (exponentialPDF r * fun y => if y < t then ENNReal.ofReal (g y) else 0)
      = (Ico 0 t).indicator fun s => ENNReal.ofReal (r * exp (-(r * s)) * g s) := by
    funext y
    rcases lt_or_ge y 0 with hy | hy
    · rw [Pi.mul_apply, exponentialPDF_of_neg hy, zero_mul,
        indicator_of_notMem fun h : y ∈ Ico 0 t => hy.not_ge h.1]
    · rw [Pi.mul_apply, exponentialPDF_of_nonneg hy]
      by_cases hyt : y < t
      · rw [ite_eq_left hyt, indicator_of_mem (show y ∈ Ico 0 t from ⟨hy, hyt⟩),
          ← ENNReal.ofReal_mul (mul_nonneg hr.le (exp_pos _).le)]
      · rw [ite_eq_right hyt, mul_zero, indicator_of_notMem fun h : y ∈ Ico 0 t => hyt h.2]
  have hc : Continuous fun s => r * exp (-(r * s)) * g s := by fun_prop
  rw [e, lintegral_indicator measurableSet_Ico, Measure.restrict_congr_set Ico_ae_eq_Ioc,
    intervalIntegral.integral_of_le ht,
    ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Ioc)]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact mul_nonneg (mul_nonneg hr.le (exp_pos _).le) (hg0 s hs.1.le)

/-- The exponential variable of rate `r` is at least `t ≥ 0` with probability `e^{-rt}`. -/
theorem expMeasure_Ici {t : ℝ} (ht : 0 ≤ t) :
    expMeasure r (Ici t) = ENNReal.ofReal (exp (-(r * t))) := by
  have := isProbabilityMeasure_expMeasure hr
  have : NullSingletonClass (expMeasure r) := by
    unfold expMeasure gammaMeasure
    infer_instance
  have h : expMeasure r (Iic t) = ENNReal.ofReal (1 - exp (-(r * t))) := by
    rw [← ofReal_cdf, cdf_expMeasure_eq hr, ite_eq_left ht]
  have h1 : exp (-(r * t)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hr.le ht))
  rw [← measure_congr Ioi_ae_eq_Ici, ← compl_Iic, prob_compl_eq_one_sub
    measurableSet_Iic, h, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (sub_nonneg.2 h1),
    sub_sub_cancel]

/-- The mean of `g (min t Y)` for an exponential variable `Y` of rate `r`. -/
theorem lintegral_expMeasure_min {g : ℝ → ℝ} (hg : Continuous g)
    (hg0 : ∀ s, 0 ≤ s → 0 ≤ g s) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ y, ENNReal.ofReal (g (min t y)) ∂expMeasure r
      = ENNReal.ofReal ((∫ s in 0..t, r * exp (-(r * s)) * g s) + g t * exp (-(r * t))) := by
  have e : ∀ y, ENNReal.ofReal (g (min t y)) = (if y < t then ENNReal.ofReal (g y) else 0)
      + (Ici t).indicator (fun _ => ENNReal.ofReal (g t)) y := fun y => by
    by_cases hy : y < t
    · rw [ite_eq_left hy, min_eq_right hy.le,
        indicator_of_notMem (show y ∉ Ici t from not_le.2 hy), add_zero]
    · rw [ite_eq_right hy, min_eq_left (not_lt.1 hy),
        indicator_of_mem (show y ∈ Ici t from not_lt.1 hy), zero_add]
  have hint : 0 ≤ ∫ s in 0..t, r * exp (-(r * s)) * g s :=
    intervalIntegral.integral_nonneg ht fun s hs =>
      mul_nonneg (mul_nonneg hr.le (exp_pos _).le) (hg0 s hs.1)
  simp only [e]
  rw [lintegral_add_right _ (measurable_const.indicator measurableSet_Ici),
    lintegral_expMeasure_ite hr hg hg0 ht, lintegral_indicator_const measurableSet_Ici,
    expMeasure_Ici hr ht, ← ENNReal.ofReal_mul (hg0 t ht),
    ← ENNReal.ofReal_add hint (mul_nonneg (hg0 t ht) (exp_pos _).le)]

omit hr in
/-- `∫₀ᵗ r e^{-rs} ds = 1 - e^{-rt}`. -/
theorem integral_rate_mul_exp_zero (t : ℝ) :
    ∫ s in 0..t, r * exp (-(r * s)) * 1 = 1 - exp (-(r * t)) := by
  have h : ∀ s, HasDerivAt (fun s => -exp (-(r * s))) (r * exp (-(r * s)) * 1) s := fun s => by
    refine (((hasDerivAt_id s).const_mul r).neg.exp.neg).congr_deriv ?_
    simp only [Pi.neg_apply, id_eq]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h s)
    ((by fun_prop : Continuous _).intervalIntegrable _ _), mul_zero, neg_zero, exp_zero]
  ring

/-- `∫₀ᵗ r e^{-rs} s ds = (1 - (1 + rt) e^{-rt})/r`. -/
theorem integral_rate_mul_exp_one (t : ℝ) :
    ∫ s in 0..t, r * exp (-(r * s)) * s = (1 - exp (-(r * t)) * (1 + r * t)) / r := by
  have h : ∀ s, HasDerivAt (fun s => -((s + 1 / r) * exp (-(r * s))))
      (r * exp (-(r * s)) * s) s := fun s => by
    refine (((hasDerivAt_id s).add_const (1 / r)).mul
      ((hasDerivAt_id s).const_mul r).neg.exp).neg.congr_deriv ?_
    simp only [Pi.neg_apply, id_eq]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h s)
    ((by fun_prop : Continuous _).intervalIntegrable _ _), mul_zero, neg_zero, exp_zero]
  field_simp
  ring

/-- `∫₀ᵗ r e^{-rs} s² ds`. -/
theorem integral_rate_mul_exp_two (t : ℝ) :
    ∫ s in 0..t, r * exp (-(r * s)) * s ^ 2
      = 2 * (1 - exp (-(r * t)) * (1 + r * t)) / r ^ 2 - t ^ 2 * exp (-(r * t)) := by
  have h : ∀ s, HasDerivAt (fun s => -((s ^ 2 + 2 * s / r + 2 / r ^ 2) * exp (-(r * s))))
      (r * exp (-(r * s)) * s ^ 2) s := fun s => by
    refine ((((hasDerivAt_pow 2 s).add (((hasDerivAt_id s).const_mul 2).div_const r)).add_const
      (2 / r ^ 2)).mul ((hasDerivAt_id s).const_mul r).neg.exp).neg.congr_deriv ?_
    simp only [Pi.neg_apply, Pi.add_apply, id_eq]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h s)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp only [mul_zero, neg_zero, exp_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_add]
  field_simp
  ring

end PhysicsMath.Mathematics
