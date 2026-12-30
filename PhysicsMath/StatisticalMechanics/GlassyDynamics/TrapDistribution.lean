module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Probability.Distributions.Exponential

/-!
# Bouchaud's trap model: the distribution of the traps and the glass transition

A system moves among traps. A trap of depth `E ≥ 0` holds it for the mean time
`τ = τ₀ e^{E/T}` (`k_B = 1`), and the depths of the traps have the density `e^{-E/T_g}/T_g`. With
`μ = T/T_g`, the variable `v = e^{-E/T} = τ₀/τ` has the density `μ v^{μ-1}` on `(0, 1]`: **the
exponential distribution of the depths becomes a power law of the times**. The time that the system
stays in a new trap exceeds `t` with probability `S(t) = ∫ e^{-t/τ} dP`, which decays like
`Γ(1+μ) (t/τ₀)^{-μ}`. Its mean is finite exactly for `T > T_g`. Below `T_g` no finite stationary
distribution of the depths exists: there is no equilibrium.

In the random energy model below the freezing temperature the number of states grows exponentially
with their energy (`SpinGlasses/RandomEnergy.lean`). This is the usual explanation of the
exponential density of the depths; nothing of the kind is derived here.

## Physical assumptions (inputs that describe the system)
The trap depths are independent with the density `e^{-E/T_g}/T_g`; the time in a trap of depth `E`
is exponential with the mean `τ₀ e^{E/T}`; every new trap is chosen afresh from this distribution.

## Main definitions
- `trapMeasure μ`: the law of `v = τ₀/τ`; `depthLaw T_g`: the law of the depth
- `meanTime τ₀ T E`, `survival μ τ₀ t`
- `IsStationaryDepthMeasure`: as many jumps leave every set of depths as enter it

## Main results
- `map_depthLaw`: `v = e^{-E/T}` has the law `trapMeasure (T/T_g)`
- `integral_exp_neg_div_meanTime`: `∫ e^{-t/τ} dP = survival (T/T_g) τ₀ t`
- `tendsto_survival_mul_rpow`: `S(t) (t/τ₀)^μ → Γ(1+μ)`
- `lintegral_meanTime`: the mean time `τ₀ μ/(μ-1)` for `μ > 1`, infinite otherwise
- `integrableOn_partitionFunction_iff`
- `exists_isStationaryDepthMeasure_iff`: an equilibrium exists exactly for `T > T_g`

## Not covered
The derivation of the model from a system of spins (for the random energy model: Ben Arous, Bovier,
Gayrard), and the critical case `μ = 1` beyond the statement that there is no equilibrium.

## References
- J. P. Bouchaud, *Weak ergodicity breaking and aging in disordered systems*, J. Phys. I France
  **2**, 1705 (1992)
- C. Monthus, J. P. Bouchaud, *Models of traps and glass phenomenology*, J. Phys. A: Math. Gen.
  **29**, 3847 (1996)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal

namespace PhysicsMath.StatisticalMechanics.GlassyDynamics

variable {μ τ₀ T Tg t : ℝ}

/-! ### The variable `v = τ₀/τ` -/

/-- The law of `v = τ₀/τ` for a new trap: the density `μ v^{μ-1}` on `(0, 1]`. -/
noncomputable def trapMeasure (μ : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc 0 1)).withDensity fun v => ENNReal.ofReal (μ * v ^ (μ - 1))

/-- `v` lies in `(0, 1]`. -/
theorem ae_trapMeasure_mem (μ : ℝ) : ∀ᵐ v ∂trapMeasure μ, v ∈ Ioc (0 : ℝ) 1 :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)

/-- Integrals with respect to the law of `v`. -/
theorem integral_trapMeasure (hμ : 0 ≤ μ) (f : ℝ → ℝ) :
    ∫ v, f v ∂trapMeasure μ = ∫ v in Ioc (0 : ℝ) 1, μ * v ^ (μ - 1) * f v := by
  rw [trapMeasure, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
  simp only [ENNReal.toReal_ofReal (mul_nonneg hμ (rpow_nonneg hv.1.le _)), smul_eq_mul]

/-- The probability that `v ≤ x` is `x^μ`. -/
theorem trapMeasure_Iic (hμ : 0 < μ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    trapMeasure μ (Iic x) = ENNReal.ofReal (x ^ μ) := by
  have h : Iic x ∩ Ioc (0 : ℝ) 1 = Ioc 0 x := by
    ext v
    simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    constructor
    · exact fun h => ⟨h.2.1, h.1⟩
    · exact fun h => ⟨h.2, h.1, h.2.trans hx1⟩
  have hint : IntegrableOn (fun v : ℝ => μ * v ^ (μ - 1)) (Ioc 0 x) :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x)
      (show -1 < μ - 1 by linarith)).1).const_mul μ
  rw [trapMeasure, withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict
    measurableSet_Iic, h, ← ofReal_integral_eq_lintegral_ofReal hint]
  · rw [← intervalIntegral.integral_of_le hx, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, zero_rpow hμ.ne']
    congr 1
    field_simp
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    exact mul_nonneg hμ.le (rpow_nonneg hv.1.le _)

/-- The law of `v` is a probability distribution. -/
theorem isProbabilityMeasure_trapMeasure (hμ : 0 < μ) : IsProbabilityMeasure (trapMeasure μ) := by
  refine ⟨?_⟩
  have h : trapMeasure μ (Iic 1) = trapMeasure μ univ := by
    refine measure_congr (eventuallyEqSet_univ.mpr ?_)
    filter_upwards [ae_trapMeasure_mem μ] with v hv using hv.2
  rw [← h, trapMeasure_Iic hμ zero_le_one le_rfl, one_rpow, ENNReal.ofReal_one]

/-! ### The depths -/

/-- The law of the depth of a new trap: the density `e^{-E/T_g}/T_g` on `E ≥ 0`. -/
noncomputable def depthLaw (Tg : ℝ) : Measure ℝ := expMeasure (1 / Tg)

/-- The mean time `τ₀ e^{E/T}` in a trap of depth `E` at the temperature `T`. -/
noncomputable def meanTime (τ₀ T E : ℝ) : ℝ := τ₀ * exp (E / T)

theorem meanTime_pos (hτ₀ : 0 < τ₀) (T E : ℝ) : 0 < meanTime τ₀ T E :=
  mul_pos hτ₀ (exp_pos _)

theorem measurable_meanTime (τ₀ T : ℝ) : Measurable (meanTime τ₀ T) := by
  unfold meanTime
  fun_prop

/-- **The exponential distribution of the depths becomes a power law**: `v = e^{-E/T}` has the
density `μ v^{μ-1}` with `μ = T/T_g`. -/
theorem map_depthLaw (hT : 0 < T) (hTg : 0 < Tg) :
    (depthLaw Tg).map (fun E => exp (-(E / T))) = trapMeasure (T / Tg) := by
  have hr : (0 : ℝ) < 1 / Tg := by positivity
  have hμ : 0 < T / Tg := div_pos hT hTg
  have : IsProbabilityMeasure (depthLaw Tg) := isProbabilityMeasure_expMeasure hr
  have := isProbabilityMeasure_trapMeasure hμ
  have hm : Measurable fun E : ℝ => exp (-(E / T)) := by fun_prop
  have : IsProbabilityMeasure ((depthLaw Tg).map fun E => exp (-(E / T))) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (expMeasure (1 / Tg)) := isProbabilityMeasure_expMeasure hr
  have hIio : ∀ a : ℝ, depthLaw Tg (Iio a) = depthLaw Tg (Iic a) := fun a => by
    have h0 : NullSingletonClass (depthLaw Tg) := by
      unfold depthLaw expMeasure gammaMeasure
      infer_instance
    exact measure_congr Iio_ae_eq_Iic
  have hcdf : ∀ a : ℝ, depthLaw Tg (Iic a)
      = ENNReal.ofReal (if 0 ≤ a then 1 - exp (-(1 / Tg * a)) else 0) := fun a => by
    rw [← cdf_expMeasure_eq hr, ofReal_cdf]
    rfl
  refine Measure.ext_of_Iic _ _ fun x => ?_
  rw [Measure.map_apply hm measurableSet_Iic]
  rcases le_or_gt x 0 with hx | hx
  · have h1 : (fun E => exp (-(E / T))) ⁻¹' Iic x = ∅ :=
      eq_empty_of_forall_notMem fun E hE => not_lt_of_ge (le_trans hE hx) (exp_pos _)
    have h2 : trapMeasure (T / Tg) (Iic x) = 0 := by
      refine measure_mono_null (fun v hv => ?_) (ae_iff.mp (ae_trapMeasure_mem (T / Tg)))
      exact fun h => not_lt_of_ge (le_trans hv hx) h.1
    rw [h1, h2, measure_empty]
  have hpre : (fun E => exp (-(E / T))) ⁻¹' Iic x = (Iio (-(T * log x)))ᶜ := by
    ext E
    rw [mem_preimage, mem_Iic, compl_Iio, mem_Ici, ← le_log_iff_exp_le hx, neg_le,
      le_div_iff₀ hT, neg_mul, mul_comm T]
  rw [hpre, prob_compl_eq_one_sub measurableSet_Iio, hIio, hcdf]
  rcases le_or_gt x 1 with hx1 | hx1
  · have hlog : log x ≤ 0 := log_nonpos hx.le hx1
    have ha : 0 ≤ -(T * log x) := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hT.le hlog)
    have hexp : exp (-(1 / Tg * -(T * log x))) = x ^ (T / Tg) := by
      rw [rpow_def_of_pos hx]
      congr 1
      ring
    rw [ite_eq_left ha, hexp, trapMeasure_Iic hμ hx.le hx1,
      ENNReal.ofReal_sub _ (rpow_nonneg hx.le _), ENNReal.ofReal_one]
    exact ENNReal.sub_sub_cancel ENNReal.one_ne_top
      (ENNReal.ofReal_le_one.mpr (rpow_le_one hx.le hx1 hμ.le))
  · have ha : ¬0 ≤ -(T * log x) := by
      rw [not_le, neg_lt_zero]
      exact mul_pos hT (log_pos hx1)
    have h2 : trapMeasure (T / Tg) (Iic x) = 1 := by
      refine le_antisymm prob_le_one ?_
      rw [← ENNReal.ofReal_one, ← one_rpow (T / Tg),
        ← trapMeasure_Iic hμ zero_le_one le_rfl]
      exact measure_mono (Iic_subset_Iic.mpr hx1.le)
    rw [ite_eq_right ha, ENNReal.ofReal_zero, tsub_zero, h2]

/-! ### The time spent in a new trap -/

/-- The probability that the system stays in a new trap longer than `t`. -/
noncomputable def survival (μ τ₀ t : ℝ) : ℝ := ∫ v, exp (-(v * t / τ₀)) ∂trapMeasure μ

/-- The survival function is the average of `e^{-t/τ}` over the depths. -/
theorem integral_exp_neg_div_meanTime (hT : 0 < T) (hTg : 0 < Tg) (τ₀ t : ℝ) :
    ∫ E, exp (-t / meanTime τ₀ T E) ∂depthLaw Tg = survival (T / Tg) τ₀ t := by
  rw [survival, ← map_depthLaw hT hTg, integral_map (by fun_prop) (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun E => ?_)
  dsimp only
  congr 1
  rw [meanTime, exp_neg]
  ring

/-- `S(t) = ∫₀¹ μ v^{μ-1} e^{-v t/τ₀} dv`. -/
theorem survival_eq_intervalIntegral (hμ : 0 ≤ μ) (τ₀ t : ℝ) :
    survival μ τ₀ t = ∫ v in (0 : ℝ)..1, μ * v ^ (μ - 1) * exp (-(v * t / τ₀)) := by
  rw [survival, integral_trapMeasure hμ, intervalIntegral.integral_of_le zero_le_one]

/-- The integrand of `survival` is at most `1` for `t ≥ 0`. -/
theorem norm_exp_neg_le_one (hτ₀ : 0 < τ₀) (ht : 0 ≤ t) {v : ℝ} (hv : 0 ≤ v) :
    ‖exp (-(v * t / τ₀))‖ ≤ 1 := by
  rw [norm_of_nonneg (exp_pos _).le, exp_le_one_iff, neg_nonpos]
  positivity

theorem integrable_exp_trapMeasure (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (ht : 0 ≤ t) :
    Integrable (fun v => exp (-(v * t / τ₀))) (trapMeasure μ) := by
  have := isProbabilityMeasure_trapMeasure hμ
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards [ae_trapMeasure_mem μ] with v hv using norm_exp_neg_le_one hτ₀ ht hv.1.le

theorem survival_nonneg (μ τ₀ t : ℝ) : 0 ≤ survival μ τ₀ t :=
  integral_nonneg fun _ => (exp_pos _).le

theorem survival_le_one (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (ht : 0 ≤ t) : survival μ τ₀ t ≤ 1 := by
  have := isProbabilityMeasure_trapMeasure hμ
  refine (integral_mono_ae (integrable_exp_trapMeasure hμ hτ₀ ht) (integrable_const 1) ?_).trans
    (by simp)
  filter_upwards [ae_trapMeasure_mem μ] with v hv
  exact (le_norm_self _).trans (norm_exp_neg_le_one hτ₀ ht hv.1.le)

/-- At the time `0` the system has not left the trap. -/
theorem survival_zero (hμ : 0 < μ) (τ₀ : ℝ) : survival μ τ₀ 0 = 1 := by
  have := isProbabilityMeasure_trapMeasure hμ
  simp [survival]

/-- The survival function decreases. -/
theorem antitoneOn_survival (hμ : 0 < μ) (hτ₀ : 0 < τ₀) :
    AntitoneOn (survival μ τ₀) (Ici 0) := by
  intro a ha b hb hab
  refine integral_mono_ae (integrable_exp_trapMeasure hμ hτ₀ hb)
    (integrable_exp_trapMeasure hμ hτ₀ ha) ?_
  filter_upwards [ae_trapMeasure_mem μ] with v hv
  have := hv.1
  gcongr

theorem measurable_survival (hμ : 0 < μ) (τ₀ : ℝ) : Measurable (survival μ τ₀) := by
  have := isProbabilityMeasure_trapMeasure hμ
  have h : StronglyMeasurable (Function.uncurry fun t v : ℝ => exp (-(v * t / τ₀))) := by
    refine Measurable.stronglyMeasurable ?_
    unfold Function.uncurry
    fun_prop
  exact h.integral_prod_right.measurable

/-- **The survival function has a power-law tail**: `S(t) (t/τ₀)^μ → Γ(1+μ)`. -/
theorem tendsto_survival_mul_rpow (hμ : 0 < μ) (hτ₀ : 0 < τ₀) :
    Tendsto (fun t => survival μ τ₀ t * (t / τ₀) ^ μ) atTop (𝓝 (Gamma (1 + μ))) := by
  have hint : IntegrableOn (fun w : ℝ => exp (-w) * w ^ (μ - 1)) (Ioi 0) :=
    GammaIntegral_convergent hμ
  have h : Tendsto (fun a : ℝ => μ * ∫ w in (0 : ℝ)..a, exp (-w) * w ^ (μ - 1)) atTop
      (𝓝 (Gamma (1 + μ))) := by
    rw [add_comm, Gamma_add_one hμ.ne', Gamma_eq_integral hμ]
    exact (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id).const_mul μ
  refine (h.comp (tendsto_id.atTop_div_const hτ₀)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  set a := t / τ₀ with ha
  have ha0 : 0 < a := div_pos ht hτ₀
  have hsub := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun w : ℝ => exp (-w) * w ^ (μ - 1)) a
  rw [mul_zero, mul_one, smul_eq_mul] at hsub
  have hpow : a ^ μ = a * a ^ (μ - 1) := by
    conv_rhs => arg 1; rw [← rpow_one a]
    rw [← rpow_add ha0, add_sub_cancel]
  change μ * ∫ w in (0 : ℝ)..a, exp (-w) * w ^ (μ - 1) = survival μ τ₀ t * a ^ μ
  rw [← hsub, survival_eq_intervalIntegral hμ.le, hpow, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [uIcc_of_le zero_le_one] at hv
  have hexp : v * t / τ₀ = a * v := by rw [ha]; ring
  simp only [hexp, mul_rpow ha0.le hv.1]
  ring

/-- The survival function vanishes at long times. -/
theorem tendsto_survival (hμ : 0 < μ) (hτ₀ : 0 < τ₀) :
    Tendsto (survival μ τ₀) atTop (𝓝 0) := by
  have h := (tendsto_survival_mul_rpow hμ hτ₀).mul
    ((tendsto_rpow_neg_atTop hμ).comp (tendsto_id.atTop_div_const hτ₀))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ha : 0 < t / τ₀ := div_pos ht hτ₀
  rw [Function.comp_apply, id_eq, rpow_neg ha.le, mul_assoc,
    mul_inv_cancel₀ (rpow_pos_of_pos ha μ).ne', mul_one]

/-! ### The glass transition -/

/-- The mean `τ₀ μ/(μ-1)` of the time spent in a new trap, for `μ > 1`. -/
noncomputable def meanWait (μ τ₀ : ℝ) : ℝ := τ₀ * μ / (μ - 1)

theorem meanWait_pos (hμ : 1 < μ) (hτ₀ : 0 < τ₀) : 0 < meanWait μ τ₀ :=
  div_pos (mul_pos hτ₀ (by linarith)) (by linarith)

/-- The average of `τ = τ₀/v` over the traps is finite exactly for `μ > 1`. -/
theorem lintegral_div_trapMeasure (hμ : 0 < μ) (hτ₀ : 0 < τ₀) :
    ∫⁻ v, ENNReal.ofReal (τ₀ / v) ∂trapMeasure μ
      = if 1 < μ then ENNReal.ofReal (meanWait μ τ₀) else ∞ := by
  have h : ∫⁻ v, ENNReal.ofReal (τ₀ / v) ∂trapMeasure μ
      = ∫⁻ v in Ioc (0 : ℝ) 1, ENNReal.ofReal (τ₀ * μ * v ^ (μ - 2)) := by
    rw [trapMeasure, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
    have hv0 : 0 < v := hv.1
    have hpow : v ^ (μ - 2) = v ^ (μ - 1) / v := by
      rw [show μ - 2 = μ - 1 - 1 by ring, rpow_sub_one hv0.ne']
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity), hpow]
    congr 1
    ring
  have hiff : IntegrableOn (fun v : ℝ => τ₀ * μ * v ^ (μ - 2)) (Ioc 0 1) ↔ 1 < μ := by
    have hc : IsUnit (τ₀ * μ) := (mul_pos hτ₀ hμ).ne'.isUnit
    rw [IntegrableOn, integrable_const_mul_iff hc, ← IntegrableOn,
      integrableOn_Ioc_iff_integrableOn_Ioo, intervalIntegral.integrableOn_Ioo_rpow_iff one_pos]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 1)] fun v : ℝ => τ₀ * μ * v ^ (μ - 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    exact mul_nonneg (mul_pos hτ₀ hμ).le (rpow_nonneg hv.1.le _)
  rw [h]
  split_ifs with h1
  · rw [← ofReal_integral_eq_lintegral_ofReal (hiff.mpr h1) hnn,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith)), one_rpow, zero_rpow (by linarith), meanWait]
    congr 1
    rw [sub_zero, show μ - 2 + 1 = μ - 1 by ring]
    ring
  · by_contra hne
    refine h1 (hiff.mp ⟨by fun_prop, ?_⟩)
    exact (hasFiniteIntegral_iff_ofReal hnn).mpr (lt_top_iff_ne_top.mpr hne)

/-- **The mean time in a new trap**: `⟨τ⟩ = τ₀ μ/(μ-1)` for `T > T_g`, and infinite otherwise. -/
theorem lintegral_meanTime (hτ₀ : 0 < τ₀) (hT : 0 < T) (hTg : 0 < Tg) :
    ∫⁻ E, ENNReal.ofReal (meanTime τ₀ T E) ∂depthLaw Tg
      = if 1 < T / Tg then ENNReal.ofReal (meanWait (T / Tg) τ₀) else ∞ := by
  rw [← lintegral_div_trapMeasure (div_pos hT hTg) hτ₀, ← map_depthLaw hT hTg,
    lintegral_map (by fun_prop) (by fun_prop)]
  refine lintegral_congr fun E => ?_
  rw [meanTime, exp_neg, div_inv_eq_mul]

/-- **The partition function** `∫ e^{E/T} e^{-E/T_g} dE` is finite exactly for `T > T_g`. -/
theorem integrableOn_partitionFunction_iff (hT : 0 < T) (hTg : 0 < Tg) :
    IntegrableOn (fun E => exp (E / T) * exp (-E / Tg)) (Ioi 0) ↔ Tg < T := by
  have h : (fun E : ℝ => exp (E / T) * exp (-E / Tg)) = fun E => exp ((1 / T - 1 / Tg) * E) := by
    funext E
    rw [← exp_add]
    congr 1
    ring
  have hiff : IntegrableOn (fun E => exp ((1 / T - 1 / Tg) * E)) (Ioi 0)
      ↔ 1 / T - 1 / Tg < 0 := by
    refine ⟨fun hi => ?_, fun ha => integrableOn_exp_mul_Ioi ha 0⟩
    by_contra ha
    have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioi 0) := by
      refine hi.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
      rw [norm_one]
      exact one_le_exp (mul_nonneg (not_lt.mp ha) (le_of_lt hE))
    rcases (integrableOn_const_iff (C := (1 : ℝ))).mp h1 with h2 | h2
    · simp at h2
    · simp at h2
  rw [h, hiff, sub_neg, one_div_lt_one_div hT hTg]

/-! ### There is no equilibrium below `T_g` -/

/-- A measure of the depths is **stationary** if as many jumps leave every set of depths as enter
it: the system leaves a trap at the rate `1/τ` and goes to a new trap. -/
def IsStationaryDepthMeasure (τ₀ T Tg : ℝ) (ν : Measure ℝ) : Prop :=
  ∀ A, MeasurableSet A →
    ∫⁻ E in A, (ENNReal.ofReal (meanTime τ₀ T E))⁻¹ ∂ν
      = (∫⁻ E, (ENNReal.ofReal (meanTime τ₀ T E))⁻¹ ∂ν) * depthLaw Tg A

/-- **A finite stationary distribution of the depths exists exactly for `T > T_g`**: below the glass
transition there is no equilibrium. -/
theorem exists_isStationaryDepthMeasure_iff (hτ₀ : 0 < τ₀) (hT : 0 < T) (hTg : 0 < Tg) :
    (∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ν ≠ 0 ∧ IsStationaryDepthMeasure τ₀ T Tg ν)
      ↔ Tg < T := by
  have : IsProbabilityMeasure (depthLaw Tg) :=
    isProbabilityMeasure_expMeasure (by positivity)
  set f : ℝ → ℝ≥0∞ := fun E => ENNReal.ofReal (meanTime τ₀ T E) with hf
  have hfm : Measurable f := (measurable_meanTime τ₀ T).ennreal_ofReal
  have hf0 : ∀ E, f E ≠ 0 := fun E => (ENNReal.ofReal_pos.mpr (meanTime_pos hτ₀ T E)).ne'
  have hft : ∀ E, f E ≠ ∞ := fun E => ENNReal.ofReal_ne_top
  have hmean : (∫⁻ E, f E ∂depthLaw Tg) ≠ ∞ ↔ Tg < T := by
    rw [hf, lintegral_meanTime hτ₀ hT hTg, ← one_lt_div hTg]
    split_ifs with h <;> simp [h]
  rw [← hmean]
  constructor
  · rintro ⟨ν, hν, hν0, hst⟩
    set c := ∫⁻ E, (f E)⁻¹ ∂ν with hc
    have hct : c ≠ ∞ := by
      have hflux : ∀ᵐ E ∂ν, 0 ≤ E := by
        have h := hst (Iio 0) measurableSet_Iio
        have h0 : depthLaw Tg (Iio 0) = 0 := by
          have hac : depthLaw Tg = (volume : Measure ℝ).withDensity (exponentialPDF (1 / Tg)) :=
            rfl
          rw [hac, withDensity_apply _ measurableSet_Iio]
          exact lintegral_exponentialPDF_of_nonpos le_rfl
        have hinv : Measurable fun E => (f E)⁻¹ := hfm.inv
        rw [h0, mul_zero, setLIntegral_eq_zero_iff measurableSet_Iio hinv] at h
        filter_upwards [h] with E hE
        by_contra hneg
        exact ENNReal.inv_ne_zero.mpr (hft E) (hE (not_le.mp hneg))
      have hb : ∀ᵐ E ∂ν, (f E)⁻¹ ≤ (ENNReal.ofReal τ₀)⁻¹ := by
        filter_upwards [hflux] with E hE
        refine ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal ?_)
        exact le_mul_of_one_le_right hτ₀.le (one_le_exp (div_nonneg hE hT.le))
      refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hb)
      rw [lintegral_const]
      exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hτ₀).ne')
        (measure_ne_top ν univ)
    have hc0 : c ≠ 0 := by
      intro h
      rw [hc, lintegral_eq_zero_iff (show Measurable fun E => (f E)⁻¹ from hfm.inv)] at h
      refine hν0 (Measure.measure_univ_eq_zero.mp ?_)
      refine measure_mono_null (fun E _ => ?_) (ae_iff.mp h)
      exact ENNReal.inv_ne_zero.mpr (hft E)
    have h1 : ν.withDensity (fun E => (f E)⁻¹) = c • depthLaw Tg := by
      refine Measure.ext fun A hA => ?_
      rw [withDensity_apply _ hA, smul_apply, smul_eq_mul]
      exact hst A hA
    have h2 : ν = c • (depthLaw Tg).withDensity f := by
      rw [← withDensity_smul_measure, ← h1]
      have hinv : Measurable fun E => (f E)⁻¹ := hfm.inv
      have h1' : (fun E => (f E)⁻¹) * f = 1 :=
        funext fun E => ENNReal.inv_mul_cancel (hf0 E) (hft E)
      rw [← withDensity_mul _ hinv hfm, h1', withDensity_one]
    intro htop
    have h3 : ν univ = ∞ := by
      rw [h2, smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        htop, smul_eq_mul, ENNReal.mul_top hc0]
    exact measure_ne_top ν univ h3
  · intro h
    have hinv : ((depthLaw Tg).withDensity f).withDensity (fun E => (f E)⁻¹) = depthLaw Tg :=
      withDensity_inv_same hfm (ae_of_all _ hf0) (ae_of_all _ hft)
    refine ⟨(depthLaw Tg).withDensity f, isFiniteMeasure_withDensity h, fun h0 => ?_,
      fun A hA => ?_⟩
    · rw [h0, withDensity_zero_left] at hinv
      exact IsProbabilityMeasure.ne_zero (depthLaw Tg) hinv.symm
    · change ∫⁻ E in A, (f E)⁻¹ ∂(depthLaw Tg).withDensity f
        = (∫⁻ E, (f E)⁻¹ ∂(depthLaw Tg).withDensity f) * depthLaw Tg A
      rw [← withDensity_apply _ hA, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
        hinv, measure_univ, one_mul]

end PhysicsMath.StatisticalMechanics.GlassyDynamics
