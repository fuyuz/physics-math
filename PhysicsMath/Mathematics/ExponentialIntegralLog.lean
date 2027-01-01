module

public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The exponential integral near zero

`∫_a^∞ e^{-t} dt/t = -log a - γ + o(1)` for `a → 0`, with Euler's constant `γ`. One integration by
parts turns the integral into `∫_a^∞ e^{-t} log t dt`, whose limit is `Γ'(1) = -γ`.

## Main results
- `integrableOn_exp_neg_div_Ioi`
- `tendsto_integral_exp_neg_div_add_log`
-/

@[expose] public section

open Real MeasureTheory Set Filter
open scoped Topology

namespace PhysicsMath.Mathematics

theorem integrableOn_exp_neg_div_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t => exp (-t) / t) (Ioi a) := by
  refine ((integrableOn_exp_neg_Ioi a).div_const a).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : a < t)
  rw [norm_of_nonneg (div_nonneg (exp_pos _).le (ha.trans ht).le)]
  exact div_le_div_of_nonneg_left (exp_pos _).le ha ht.le

private theorem integrableOn_log_mul_exp_neg :
    IntegrableOn (fun t => log t * exp (-t)) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have h : IntervalIntegrable log volume 0 1 := intervalIntegral.intervalIntegrable_log'
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h
    refine h.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_of_nonneg (exp_pos _).le, exp_le_one_iff, neg_nonpos]
    exact ht.1.le
  · have h := (GammaIntegral_convergent two_pos).mono_set (Ioi_subset_Ioi zero_le_one)
    refine h.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have h1 := log_nonneg ht.le
    rw [norm_mul, norm_of_nonneg h1, norm_of_nonneg (exp_pos _).le, show (2 : ℝ) - 1 = 1 by
      norm_num, rpow_one, mul_comm (exp (-t))]
    exact mul_le_mul_of_nonneg_right (log_le_self (one_pos.trans ht).le) (exp_pos _).le

private theorem integral_exp_neg_div_eq {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi a, exp (-t) / t = (∫ t in Ioi a, log t * exp (-t)) - log a * exp (-a) := by
  have hd : ∀ t ∈ Ici a, HasDerivAt (fun t => -(log t * exp (-t)))
      (log t * exp (-t) - exp (-t) / t) t := by
    intro t ht
    have ht0 : t ≠ 0 := (ha.trans_le ht).ne'
    refine ((hasDerivAt_log ht0).mul (hasDerivAt_neg t).exp).neg.congr_deriv ?_
    ring
  have hi := (integrableOn_log_mul_exp_neg.mono_set (Ioi_subset_Ioi ha.le))
  have hlim : Tendsto (fun t => -(log t * exp (-t))) atTop (𝓝 0) := by
    have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
    have h0 : Tendsto (fun t => log t * exp (-t)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ h
      filter_upwards [eventually_ge_atTop 1] with t ht
      rw [norm_mul, norm_of_nonneg (log_nonneg ht), norm_of_nonneg (exp_pos _).le, pow_one]
      exact mul_le_mul_of_nonneg_right (log_le_self (zero_le_one.trans ht)) (exp_pos _).le
    simpa using h0.neg
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd
    (hi.sub (integrableOn_exp_neg_div_Ioi ha)) hlim
  rw [integral_sub hi (integrableOn_exp_neg_div_Ioi ha)] at h
  linarith

/-- **The exponential integral near zero**: `∫_a^∞ e^{-t}/t dt + log a → -γ`. -/
theorem tendsto_integral_exp_neg_div_add_log :
    Tendsto (fun a => (∫ t in Ioi a, exp (-t) / t) + log a) (𝓝[>] 0)
      (𝓝 (-eulerMascheroniConstant)) := by
  have hγ : ∫ t in Ioi 0, log t * exp (-t) = -eulerMascheroniConstant := by
    rw [eulerMascheroniConstant_eq_neg_deriv, neg_neg, deriv_Gamma_one_eq_integral_log]
  have h1 : Tendsto (fun a => ∫ t in Ioi a, log t * exp (-t)) (𝓝[>] 0)
      (𝓝 (-eulerMascheroniConstant)) := by
    have hi1 : IntegrableOn (fun t => log t * exp (-t)) (Icc 0 1) :=
      (integrableOn_Icc_iff_integrableOn_Ioc).2
        (integrableOn_log_mul_exp_neg.mono_set Ioc_subset_Ioi_self)
    have hc := intervalIntegral.continuousOn_primitive_interval
      (a := (0 : ℝ)) (b := 1) (μ := volume) (f := fun t => log t * exp (-t))
      (by rwa [uIcc_of_le zero_le_one])
    have h0 : Tendsto (fun a => ∫ t in (0 : ℝ)..a, log t * exp (-t)) (𝓝[>] 0) (𝓝 0) := by
      have h := (hc 0 left_mem_uIcc).tendsto
      rw [intervalIntegral.integral_same, uIcc_of_le zero_le_one] at h
      refine h.mono_left ?_
      rw [← nhdsWithin_Ioo_eq_nhdsGT one_pos]
      exact nhdsWithin_mono _ Ioo_subset_Icc_self
    have h2 := h0.const_sub (-eulerMascheroniConstant)
    rw [sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    have h3 := intervalIntegral.integral_interval_add_Ioi integrableOn_log_mul_exp_neg
      (integrableOn_log_mul_exp_neg.mono_set (Ioi_subset_Ioi ha.le))
    rw [hγ] at h3
    rw [← h3, add_sub_cancel_left]
  have h2 : Tendsto (fun a => log a * (1 - exp (-a))) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_log_mul_rpow_nhdsGT_zero one_pos).norm
    rw [norm_zero] at h
    refine squeeze_zero_norm' ?_ h
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    have h3 : 0 ≤ 1 - exp (-a) := sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 ha.le))
    have h4 : 1 - exp (-a) ≤ a := by linarith [add_one_le_exp (-a)]
    rw [rpow_one, norm_mul, norm_mul, norm_of_nonneg h3, norm_of_nonneg ha.le]
    exact mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
  have h := h1.add h2
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  rw [integral_exp_neg_div_eq ha]
  ring

end PhysicsMath.Mathematics
