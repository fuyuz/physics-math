module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PhysicsMath.StatisticalMechanics.GlassyDynamics.Renewal

/-!
# The equation of the trap model and the rate of the jumps

Apart from the start, the renewal measure has a density `m(t)`, the rate of the jumps. The law of
the trap that is occupied at the time `t` has the density

`g_t(v) = ∫_{[0,t]} e^{-(t-x)/τ} U(dx)`, `1/τ = v/τ₀`,

with respect to the law of a new trap. It solves the equation of the model

`∂_t g_t(v) = -g_t(v)/τ + m(t)`, `m(t) = ∫ g_t(v)/τ dP`, `g_0 = 1`:

traps are left at the rate `1/τ`, and every jump leads to a new trap. The rate of the jumps
decreases with time, at every temperature. The proof uses
`m(a+b) = ∫ g_a g_b / τ dP`, which comes from the symmetry of the generator.

## Physical assumptions (inputs that describe the system)
Those of `Renewal`.

## Main definitions
- `occupationDensity μ τ₀ t v`, `jumpRate μ τ₀ t`

## Main results
- `renewalMeasure_eq`: `U = δ_0 + m(t) dt`
- `hasDerivAt_occupationDensity`: the equation of the model
- `antitoneOn_jumpRate`: the rate of the jumps decreases

## References
- C. Monthus, J. P. Bouchaud, *Models of traps and glass phenomenology*, J. Phys. A: Math. Gen.
  **29**, 3847 (1996)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal

namespace PhysicsMath.StatisticalMechanics.GlassyDynamics

variable {μ τ₀ t v : ℝ}

/-- The density of the law of the trap occupied at the time `t` with respect to the law of a new
trap. -/
noncomputable def occupationDensity (μ τ₀ t v : ℝ) : ℝ :=
  ∫ x in Icc 0 t, exp (-(v * (t - x) / τ₀)) ∂renewalMeasure μ τ₀

/-- The rate `m(t) = ∫ g_t/τ dP` of the jumps. -/
noncomputable def jumpRate (μ τ₀ t : ℝ) : ℝ :=
  ∫ v, v / τ₀ * occupationDensity μ τ₀ t v ∂trapMeasure μ

/-! ### The density of the renewal measure -/

/-- The law of the time spent in a new trap has the density `∫ e^{-t/τ}/τ dP` on `(0, ∞)`. -/
private theorem lintegral_stayTime (hμ : 0 < μ) (hτ₀ : 0 < τ₀) {φ : ℝ → ℝ≥0∞}
    (hφ : Measurable φ) :
    ∫⁻ z, φ (stayTime τ₀ z) ∂stepLaw μ
      = ∫⁻ x in Ioi 0, φ x * ∫⁻ v, ENNReal.ofReal (v / τ₀ * exp (-(v * x / τ₀)))
          ∂trapMeasure μ := by
  have := isProbabilityMeasure_trapMeasure hμ
  have := isProbabilityMeasure_expMeasure_one
  have hinner : ∀ v ∈ Ioc (0 : ℝ) 1, ∫⁻ y, φ (stayTime τ₀ (v, y)) ∂expMeasure 1
      = ∫⁻ x in Ioi 0, φ x * ENNReal.ofReal (v / τ₀ * exp (-(v * x / τ₀))) := by
    intro v hv
    have ha : 0 < v / τ₀ := div_pos hv.1 hτ₀
    set F : ℝ → ℝ≥0∞ := fun y => (Ioi (0 : ℝ)).indicator
      (fun y => ENNReal.ofReal (exp (-y)) * φ (τ₀ * y / v)) y with hF
    have hFm : Measurable F :=
      (Measurable.mul (by fun_prop) (hφ.comp (by fun_prop))).indicator measurableSet_Ioi
    have hsub : ∫⁻ y, F y = ENNReal.ofReal (v / τ₀) * ∫⁻ x, F (v / τ₀ * x) := by
      rw [← lintegral_map hFm (measurable_const_mul _), Real.map_volume_mul_left ha.ne',
        lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul ha.le,
        abs_of_pos (inv_pos.mpr ha), mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one, one_mul]
    have h1 : ∫⁻ y, φ (stayTime τ₀ (v, y)) ∂expMeasure 1 = ∫⁻ y, F y := by
      rw [lintegral_expMeasure_one (fun y => φ (stayTime τ₀ (v, y)))
        (hφ.comp ((measurable_stayTime τ₀).comp measurable_prodMk_left)), hF,
        lintegral_indicator measurableSet_Ioi]
      rfl
    rw [h1, hsub, ← lintegral_const_mul _ (show Measurable fun x => F (v / τ₀ * x) from
      hFm.comp (measurable_const_mul _)), ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun x => ?_
    have hiff : v / τ₀ * x ∈ Ioi (0 : ℝ) ↔ x ∈ Ioi (0 : ℝ) := mul_pos_iff_of_pos_left ha
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · have h2 : τ₀ * (v / τ₀ * x) / v = x := by
        have := hτ₀.ne'
        have := hv.1.ne'
        field_simp
      have h3 : v / τ₀ * x = v * x / τ₀ := by ring
      simp only [hF]
      rw [indicator_of_mem (hiff.mpr hx), indicator_of_mem hx, h2, h3,
        ENNReal.ofReal_mul ha.le]
      ring
    · simp only [hF]
      rw [indicator_of_notMem (mt hiff.mp hx), indicator_of_notMem hx, mul_zero]
  have h : ∀ᵐ v ∂trapMeasure μ, ∫⁻ y, φ (stayTime τ₀ (v, y)) ∂expMeasure 1
      = ∫⁻ x in Ioi 0, φ x * ENNReal.ofReal (v / τ₀ * exp (-(v * x / τ₀))) := by
    filter_upwards [ae_trapMeasure_mem μ] with v hv using hinner v hv
  have hm : Measurable (Function.uncurry fun v x : ℝ =>
      φ x * ENNReal.ofReal (v / τ₀ * exp (-(v * x / τ₀)))) := by
    unfold Function.uncurry
    exact (hφ.comp measurable_snd).mul (by fun_prop)
  unfold stepLaw
  rw [lintegral_prod (fun z => φ (stayTime τ₀ z))
      (hφ.comp (measurable_stayTime τ₀)).aemeasurable, lintegral_congr_ae h,
    lintegral_lintegral_swap hm.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  exact lintegral_const_mul _ (by fun_prop)

/-- The renewal equation: the start, and a last jump followed by one more. -/
private theorem lintegral_renewalMeasure_eq (hμ : 0 < μ) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x, φ x ∂renewalMeasure μ τ₀
      = φ 0 + ∫⁻ x, ∫⁻ z, φ (x + stayTime τ₀ z) ∂stepLaw μ ∂renewalMeasure μ τ₀ := by
  have := isProbabilityMeasure_stepLaw hμ
  have := isProbabilityMeasure_walkLaw hμ
  have hm : Measurable fun p : ℝ × ℝ × ℝ => φ (p.1 + stayTime τ₀ p.2) :=
    hφ.comp (measurable_fst.add ((measurable_stayTime τ₀).comp measurable_snd))
  unfold renewalMeasure
  rw [lintegral_sum_measure, lintegral_sum_measure,
    tsum_eq_zero_add' CompleteLattice.summable]
  congr 1
  · rw [lintegral_map hφ (measurable_jumpTime τ₀ 0)]
    simp [jumpTime]
  refine tsum_congr fun n => ?_
  have h : ∀ ω, φ (jumpTime τ₀ (n + 1) ω)
      = φ (jumpTime τ₀ n ω + stayTime τ₀ (ω n)) := fun ω => by rw [jumpTime_succ]
  rw [lintegral_map hφ (measurable_jumpTime τ₀ (n + 1)), lintegral_congr h,
    ← lintegral_map (g := fun ω => (jumpTime τ₀ n ω, ω n)) hm
      ((measurable_jumpTime τ₀ n).prodMk (measurable_pi_apply n)),
    map_jumpTime_prod hμ, lintegral_prod _ hm.aemeasurable]

/-- The rate of the jumps before the measure is known to have no atoms. -/
private noncomputable def rateAux (μ τ₀ t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Iio t, ∫⁻ v, ENNReal.ofReal (v / τ₀ * exp (-(v * (t - x) / τ₀))) ∂trapMeasure μ
    ∂renewalMeasure μ τ₀

private theorem measurable_rateKernel (hμ : 0 < μ) (τ₀ : ℝ) :
    Measurable fun u : ℝ =>
      ∫⁻ v, ENNReal.ofReal (v / τ₀ * exp (-(v * u / τ₀))) ∂trapMeasure μ := by
  have := isProbabilityMeasure_trapMeasure hμ
  have h : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal (p.2 / τ₀ * exp (-(p.2 * p.1 / τ₀))) := by fun_prop
  exact h.lintegral_prod_right'

private theorem lintegral_renewalMeasure_eq_density (hμ : 0 < μ) (hτ₀ : 0 < τ₀) {φ : ℝ → ℝ≥0∞}
    (hφ : Measurable φ) :
    ∫⁻ x, φ x ∂renewalMeasure μ τ₀ = φ 0 + ∫⁻ t in Ioi 0, φ t * rateAux μ τ₀ t := by
  have : SFinite (renewalMeasure μ τ₀) := by
    have := isProbabilityMeasure_walkLaw hμ
    unfold renewalMeasure
    infer_instance
  set k : ℝ → ℝ≥0∞ := fun u =>
    ∫⁻ v, ENNReal.ofReal (v / τ₀ * exp (-(v * u / τ₀))) ∂trapMeasure μ with hk
  have hkm : Measurable k := measurable_rateKernel hμ τ₀
  set F : ℝ → ℝ → ℝ≥0∞ := fun x t => (Ioi x).indicator (fun t => φ t * k (t - x)) t with hF
  have hFm : Measurable (Function.uncurry F) := by
    have h : Function.uncurry F = {p : ℝ × ℝ | p.1 < p.2}.indicator
        fun p => φ p.2 * k (p.2 - p.1) := by
      funext p
      simp only [Function.uncurry, hF, indicator, mem_Ioi, mem_ofPred_eq]
    rw [h]
    exact ((hφ.comp measurable_snd).mul (hkm.comp (measurable_snd.sub measurable_fst))).indicator
      (measurableSet_lt measurable_fst measurable_snd)
  have hinner : ∀ x, ∫⁻ z, φ (x + stayTime τ₀ z) ∂stepLaw μ = ∫⁻ t, F x t := fun x => by
    rw [lintegral_stayTime hμ hτ₀ (show Measurable fun z => φ (x + z) from
      hφ.comp (measurable_const_add x)), ← lintegral_indicator measurableSet_Ioi,
      ← lintegral_sub_right_eq_self _ x]
    refine lintegral_congr fun t => ?_
    have hiff : t - x ∈ Ioi (0 : ℝ) ↔ t ∈ Ioi x := sub_pos
    simp only [hF]
    by_cases ht : t ∈ Ioi x
    · rw [indicator_of_mem (hiff.mpr ht), indicator_of_mem ht, add_sub_cancel]
    · rw [indicator_of_notMem (mt hiff.mp ht), indicator_of_notMem ht]
  rw [lintegral_renewalMeasure_eq hμ hφ, lintegral_congr hinner,
    lintegral_lintegral_swap hFm.aemeasurable]
  congr 1
  have h : ∀ t, ∫⁻ x, F x t ∂renewalMeasure μ τ₀ = φ t * rateAux μ τ₀ t := fun t => by
    have h1 : ∀ x, F x t = (Iio t).indicator (fun x => φ t * k (t - x)) x := fun x => by
      simp only [hF, indicator, mem_Ioi, mem_Iio]
    rw [lintegral_congr h1, lintegral_indicator measurableSet_Iio,
      lintegral_const_mul _ (show Measurable fun x => k (t - x) from
        hkm.comp (measurable_const.sub measurable_id))]
    rfl
  rw [lintegral_congr h, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr_ae (ae_of_all _ fun t => ?_)
  by_cases ht : t ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem ht]
  rw [indicator_of_notMem ht]
  -- there are no jumps before the start
  have h0 : rateAux μ τ₀ t = 0 := by
    refine setLIntegral_measure_zero _ _ (measure_mono_null ?_
      (ae_iff.mp (ae_renewalMeasure_nonneg hμ hτ₀)))
    exact fun x (hx : x < t) => not_le.mpr (hx.trans_le (not_lt.mp ht))
  dsimp only
  rw [h0, mul_zero]

/-- The renewal measure has no atoms after the start. -/
theorem renewalMeasure_singleton (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (ht : t ≠ 0) :
    renewalMeasure μ τ₀ {t} = 0 := by
  rw [← lintegral_indicator_one (measurableSet_singleton t),
    lintegral_renewalMeasure_eq_density hμ hτ₀
      (measurable_one.indicator (measurableSet_singleton t)),
    indicator_of_notMem (by simpa using ht.symm), zero_add]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  have h : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), x ≠ t :=
    ae_restrict_of_ae (by simp [ae_iff])
  filter_upwards [h] with x hx
  rw [indicator_of_notMem (by simpa using hx), zero_mul]

/-! ### The occupation of the traps -/

private theorem integrableOn_exp_renewalMeasure (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (t : ℝ)
    (hv : 0 ≤ v) :
    IntegrableOn (fun x => exp (-(v * (t - x) / τ₀))) (Icc 0 t) (renewalMeasure μ τ₀) := by
  have := isFiniteMeasure_restrict.mpr (renewalMeasure_Icc_lt_top hμ hτ₀ t).ne
  refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact norm_exp_neg_le_one hτ₀ (sub_nonneg.mpr hx.2) hv

theorem occupationDensity_nonneg (μ τ₀ t v : ℝ) : 0 ≤ occupationDensity μ τ₀ t v :=
  integral_nonneg fun _ => (exp_pos _).le

private theorem measurable_occupationDensity (hμ : 0 < μ) (τ₀ t : ℝ) :
    Measurable (occupationDensity μ τ₀ t) := by
  have : SFinite (renewalMeasure μ τ₀) := by
    have := isProbabilityMeasure_walkLaw hμ
    unfold renewalMeasure
    infer_instance
  have h : StronglyMeasurable (Function.uncurry fun v x : ℝ => exp (-(v * (t - x) / τ₀))) := by
    refine Measurable.stronglyMeasurable ?_
    unfold Function.uncurry
    fun_prop
  exact (h.integral_prod_right (ν := (renewalMeasure μ τ₀).restrict (Icc 0 t))).measurable

/-- **The law of the occupied trap is normalized**: `∫ g_t dP = 1`. -/
private theorem lintegral_occupationDensity (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (ht : 0 ≤ t) :
    ∫⁻ v, ENNReal.ofReal (occupationDensity μ τ₀ t v) ∂trapMeasure μ = 1 := by
  have := isProbabilityMeasure_trapMeasure hμ
  have := isProbabilityMeasure_walkLaw hμ
  have := isFiniteMeasure_restrict.mpr (renewalMeasure_Icc_lt_top hμ hτ₀ t).ne
  have h1 : persistence μ τ₀ t 0 = 1 := by
    have h : noJump τ₀ t 0 = univ := eq_univ_of_forall fun ω n => by
      rw [add_zero, Ioc_self]
      exact notMem_empty _
    rw [persistence, h, probReal_univ]
  have h2 : walkLaw μ (stayEvent τ₀ t 0 univ) = 1 := by
    rw [← measure_congr (noJump_ae_eq_stayEvent hμ hτ₀ ht), ← ENNReal.ofReal_one, ← h1,
      persistence, ofReal_measureReal]
  have h3 : ∀ᵐ v ∂trapMeasure μ, ENNReal.ofReal (occupationDensity μ τ₀ t v)
      = ∫⁻ x in Icc 0 t, ENNReal.ofReal (exp (-(v * (t - x) / τ₀))) ∂renewalMeasure μ τ₀ := by
    filter_upwards [ae_trapMeasure_mem μ] with v hv
    exact ofReal_integral_eq_lintegral_ofReal
      (integrableOn_exp_renewalMeasure hμ hτ₀ t hv.1.le) (ae_of_all _ fun _ => (exp_pos _).le)
  have h4 : ∀ x ∈ Icc 0 t, ∫⁻ v, ENNReal.ofReal (exp (-(v * (t - x) / τ₀))) ∂trapMeasure μ
      = ENNReal.ofReal (survivalOn μ τ₀ univ (t + 0 - x)) := fun x hx => by
    rw [add_zero, survivalOn_univ, survival, ofReal_integral_eq_lintegral_ofReal
      (integrable_exp_trapMeasure hμ hτ₀ (sub_nonneg.mpr hx.2))
      (ae_of_all _ fun _ => (exp_pos _).le)]
  rw [lintegral_congr_ae h3, lintegral_lintegral_swap (Measurable.aemeasurable (by
      unfold Function.uncurry
      fun_prop)), setLIntegral_congr_fun measurableSet_Icc h4,
    ← walkLaw_stayEvent hμ hτ₀ le_rfl MeasurableSet.univ, h2]

theorem integrable_occupationDensity (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (ht : 0 ≤ t) :
    Integrable (occupationDensity μ τ₀ t) (trapMeasure μ) := by
  refine ⟨(measurable_occupationDensity hμ τ₀ t).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (occupationDensity_nonneg _ _ _))).mpr ?_⟩
  rw [lintegral_occupationDensity hμ hτ₀ ht]
  exact ENNReal.one_lt_top

/-- **The law of the occupied trap is normalized**: `∫ g_t dP = 1`. -/
theorem integral_occupationDensity (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (ht : 0 ≤ t) :
    ∫ v, occupationDensity μ τ₀ t v ∂trapMeasure μ = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (occupationDensity_nonneg _ _ _))
    (measurable_occupationDensity hμ τ₀ t).aestronglyMeasurable,
    lintegral_occupationDensity hμ hτ₀ ht, ENNReal.toReal_one]

private theorem integrable_rate_mul (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (ht : 0 ≤ t) :
    Integrable (fun v => v / τ₀ * occupationDensity μ τ₀ t v) (trapMeasure μ) := by
  refine (integrable_occupationDensity hμ hτ₀ ht).bdd_mul (c := τ₀⁻¹)
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_trapMeasure_mem μ] with v hv
  rw [norm_of_nonneg (div_nonneg hv.1.le hτ₀.le), ← one_div]
  exact div_le_div_of_nonneg_right hv.2 hτ₀.le

theorem jumpRate_nonneg (hτ₀ : 0 < τ₀) (μ t : ℝ) : 0 ≤ jumpRate μ τ₀ t := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_trapMeasure_mem μ] with v hv
  exact mul_nonneg (div_nonneg hv.1.le hτ₀.le) (occupationDensity_nonneg _ _ _ _)

/-- The rate of the jumps is at most `1/τ₀`. -/
theorem jumpRate_le (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (ht : 0 ≤ t) : jumpRate μ τ₀ t ≤ τ₀⁻¹ := by
  have h : ∀ᵐ v ∂trapMeasure μ, v / τ₀ * occupationDensity μ τ₀ t v
      ≤ τ₀⁻¹ * occupationDensity μ τ₀ t v := by
    filter_upwards [ae_trapMeasure_mem μ] with v hv
    refine mul_le_mul_of_nonneg_right ?_ (occupationDensity_nonneg _ _ _ _)
    rw [← one_div]
    exact div_le_div_of_nonneg_right hv.2 hτ₀.le
  refine (integral_mono_ae (integrable_rate_mul hμ hτ₀ ht)
    ((integrable_occupationDensity hμ hτ₀ ht).const_mul _) h).trans_eq ?_
  rw [integral_const_mul, integral_occupationDensity hμ hτ₀ ht, mul_one]

private theorem rateAux_eq_jumpRate (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (ht : 0 < t) :
    rateAux μ τ₀ t = ENNReal.ofReal (jumpRate μ τ₀ t) := by
  have := isProbabilityMeasure_trapMeasure hμ
  have := isFiniteMeasure_restrict.mpr (renewalMeasure_Icc_lt_top hμ hτ₀ t).ne
  have hset : (renewalMeasure μ τ₀).restrict (Iio t)
      = (renewalMeasure μ τ₀).restrict (Icc 0 t) := by
    refine Measure.restrict_congr_set (eventuallyEqSet_iff.mpr ?_)
    have h : ∀ᵐ x ∂renewalMeasure μ τ₀, x ≠ t := by
      simpa [ae_iff] using renewalMeasure_singleton hμ hτ₀ ht.ne'
    filter_upwards [ae_renewalMeasure_nonneg hμ hτ₀, h] with x h0 hx
    exact ⟨fun hxt => ⟨h0, le_of_lt hxt⟩, fun hxt => lt_of_le_of_ne hxt.2 hx⟩
  have h : ∀ᵐ v ∂trapMeasure μ, ENNReal.ofReal (v / τ₀ * occupationDensity μ τ₀ t v)
      = ∫⁻ x in Icc 0 t, ENNReal.ofReal (v / τ₀ * exp (-(v * (t - x) / τ₀)))
          ∂renewalMeasure μ τ₀ := by
    filter_upwards [ae_trapMeasure_mem μ] with v hv
    have ha : 0 ≤ v / τ₀ := div_nonneg hv.1.le hτ₀.le
    rw [occupationDensity, ← integral_const_mul]
    exact ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_exp_renewalMeasure hμ hτ₀ t hv.1.le).const_mul _)
      (ae_of_all _ fun _ => mul_nonneg ha (exp_pos _).le)
  have hnn : 0 ≤ᵐ[trapMeasure μ] fun v => v / τ₀ * occupationDensity μ τ₀ t v := by
    filter_upwards [ae_trapMeasure_mem μ] with v hv
    exact mul_nonneg (div_nonneg hv.1.le hτ₀.le) (occupationDensity_nonneg _ _ _ _)
  rw [jumpRate, ofReal_integral_eq_lintegral_ofReal (integrable_rate_mul hμ hτ₀ ht.le) hnn,
    lintegral_congr_ae h, rateAux, hset, lintegral_lintegral_swap (Measurable.aemeasurable (by
      unfold Function.uncurry
      fun_prop))]

/-- **The renewal measure is the start and the rate of the jumps**: `U = δ_0 + m(t) dt`. -/
theorem renewalMeasure_eq (hμ : 0 < μ) (hτ₀ : 0 < τ₀) :
    renewalMeasure μ τ₀ = Measure.dirac 0
      + (volume.restrict (Ioi 0)).withDensity fun t => ENNReal.ofReal (jumpRate μ τ₀ t) := by
  refine Measure.ext fun A hA => ?_
  rw [← lintegral_indicator_one hA,
    lintegral_renewalMeasure_eq_density hμ hτ₀ (measurable_one.indicator hA), add_apply,
    Measure.dirac_apply' _ hA, withDensity_apply _ hA, ← lintegral_indicator hA]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [rateAux_eq_jumpRate hμ hτ₀ ht]
  by_cases h : t ∈ A
  · rw [indicator_of_mem h, indicator_of_mem h, Pi.one_apply, one_mul]
  · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]

theorem measurable_jumpRate (hμ : 0 < μ) (τ₀ : ℝ) : Measurable (jumpRate μ τ₀) := by
  have := isProbabilityMeasure_trapMeasure hμ
  have : SFinite (renewalMeasure μ τ₀) := by
    have := isProbabilityMeasure_walkLaw hμ
    unfold renewalMeasure
    infer_instance
  have h1 : StronglyMeasurable fun p : ℝ × ℝ => occupationDensity μ τ₀ p.1 p.2 := by
    set F : ℝ × ℝ → ℝ → ℝ := fun p x => {q : (ℝ × ℝ) × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1.1}.indicator
      (fun q => exp (-(q.1.2 * (q.1.1 - q.2) / τ₀))) (p, x) with hF
    have hFm : StronglyMeasurable (Function.uncurry F) := by
      refine Measurable.stronglyMeasurable ?_
      refine (Measurable.indicator (by fun_prop) ?_ :
        Measurable ({q : (ℝ × ℝ) × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1.1}.indicator
          fun q => exp (-(q.1.2 * (q.1.1 - q.2) / τ₀))))
      exact (measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
    have h : (fun p : ℝ × ℝ => occupationDensity μ τ₀ p.1 p.2)
        = fun p => ∫ x, F p x ∂renewalMeasure μ τ₀ := by
      funext p
      rw [occupationDensity, ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [hF, indicator, mem_Icc, mem_ofPred_eq]
    rw [h]
    exact hFm.integral_prod_right
  have h2 : StronglyMeasurable (Function.uncurry fun t v : ℝ =>
      v / τ₀ * occupationDensity μ τ₀ t v) := by
    refine StronglyMeasurable.mul (Measurable.stronglyMeasurable ?_) h1
    fun_prop
  exact h2.integral_prod_right.measurable

theorem intervalIntegrable_jumpRate (hμ : 0 < μ) (hτ₀ : 0 < τ₀) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : IntervalIntegrable (jumpRate μ τ₀) volume a b := by
  refine (intervalIntegrable_const (c := τ₀⁻¹)).mono_fun'
    (measurable_jumpRate hμ τ₀).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  have hx0 : 0 ≤ x := (le_min ha hb).trans hx.1.le
  rw [norm_of_nonneg (jumpRate_nonneg hτ₀ _ _)]
  exact jumpRate_le hμ hτ₀ hx0

/-- Integrals over the renewal measure: the start and the integral with the rate. -/
theorem setIntegral_renewalMeasure (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (ht : 0 ≤ t) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc 0 t) (renewalMeasure μ τ₀)) :
    ∫ x in Icc 0 t, f x ∂renewalMeasure μ τ₀
      = f 0 + ∫ x in (0 : ℝ)..t, jumpRate μ τ₀ x * f x := by
  have hm : Measurable fun x => ENNReal.ofReal (jumpRate μ τ₀ x) :=
    (measurable_jumpRate hμ τ₀).ennreal_ofReal
  have hset : Icc 0 t ∩ Ioi 0 = Ioc 0 t := by
    ext x
    simp only [mem_inter_iff, mem_Icc, mem_Ioi, mem_Ioc]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.le, h.2⟩, h.1⟩⟩
  have hres : (renewalMeasure μ τ₀).restrict (Icc 0 t) = Measure.dirac 0
      + (volume.restrict (Ioc 0 t)).withDensity fun x => ENNReal.ofReal (jumpRate μ τ₀ x) := by
    have h0 : (0 : ℝ) ∈ Icc 0 t := left_mem_Icc.mpr ht
    conv_lhs => rw [renewalMeasure_eq hμ hτ₀]
    rw [Measure.restrict_add, restrict_withDensity measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc, hset,
      restrict_dirac' measurableSet_Icc, ite_eq_left h0]
  unfold IntegrableOn at hf
  rw [hres] at hf ⊢
  rw [integral_add_measure hf.left_of_add_measure hf.right_of_add_measure, integral_dirac,
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le ht]
  simp only [ENNReal.toReal_ofReal (jumpRate_nonneg hτ₀ _ _), smul_eq_mul]

/-- `g_t = e^{-t/τ} (1 + ∫₀^t e^{x/τ} m(x) dx)`. -/
theorem occupationDensity_eq (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (ht : 0 ≤ t) (hv : 0 ≤ v) :
    occupationDensity μ τ₀ t v = exp (-(v / τ₀ * t))
      * (1 + ∫ x in (0 : ℝ)..t, exp (v / τ₀ * x) * jumpRate μ τ₀ x) := by
  rw [occupationDensity, setIntegral_renewalMeasure hμ hτ₀ ht
    (integrableOn_exp_renewalMeasure hμ hτ₀ t hv), mul_add, mul_one,
    ← intervalIntegral.integral_const_mul]
  congr 1
  · congr 1
    ring
  refine intervalIntegral.integral_congr fun x _ => ?_
  have h : exp (-(v * (t - x) / τ₀)) = exp (-(v / τ₀ * t)) * exp (v / τ₀ * x) := by
    rw [← exp_add]
    congr 1
    ring
  rw [h]
  ring

/-- At the start all traps are new: `g_0 = 1`. -/
theorem occupationDensity_zero (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (hv : 0 ≤ v) :
    occupationDensity μ τ₀ 0 v = 1 := by
  rw [occupationDensity_eq hμ hτ₀ le_rfl hv]
  simp

private theorem occupationDensity_le (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (ht : 0 ≤ t) (hv : 0 ≤ v) :
    occupationDensity μ τ₀ t v ≤ 1 + t * τ₀⁻¹ := by
  rw [occupationDensity, setIntegral_renewalMeasure hμ hτ₀ ht
    (integrableOn_exp_renewalMeasure hμ hτ₀ t hv)]
  refine add_le_add ((le_norm_self _).trans (norm_exp_neg_le_one hτ₀ (sub_nonneg.mpr ht) hv)) ?_
  have h : ∀ x ∈ uIoc 0 t, ‖jumpRate μ τ₀ x * exp (-(v * (t - x) / τ₀))‖ ≤ τ₀⁻¹ := by
    intro x hx
    rw [uIoc_of_le ht] at hx
    rw [norm_mul, norm_of_nonneg (jumpRate_nonneg hτ₀ _ _)]
    exact (mul_le_mul (jumpRate_le hμ hτ₀ hx.1.le)
      (norm_exp_neg_le_one hτ₀ (sub_nonneg.mpr hx.2) hv) (norm_nonneg _)
      (inv_nonneg.mpr hτ₀.le)).trans_eq (mul_one _)
  refine (le_norm_self _).trans ((intervalIntegral.norm_integral_le_of_norm_le_const h).trans_eq ?_)
  rw [sub_zero, abs_of_nonneg ht, mul_comm]

private theorem intervalIntegrable_exp_mul_jumpRate (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (v : ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun x => exp (v / τ₀ * x) * jumpRate μ τ₀ x) volume a b :=
  (intervalIntegrable_jumpRate hμ hτ₀ ha hb).continuousOn_mul
    (Continuous.continuousOn (by fun_prop))

theorem continuousOn_occupationDensity (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (hv : 0 ≤ v) {T : ℝ}
    (hT : 0 ≤ T) : ContinuousOn (fun t => occupationDensity μ τ₀ t v) (Icc 0 T) := by
  have h := intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_exp_mul_jumpRate hμ hτ₀ v le_rfl hT) left_mem_uIcc
  rw [uIcc_of_le hT] at h
  refine (ContinuousOn.mul (by fun_prop) (continuousOn_const.add h) :
    ContinuousOn (fun t => exp (-(v / τ₀ * t))
      * (1 + ∫ x in (0 : ℝ)..t, exp (v / τ₀ * x) * jumpRate μ τ₀ x)) (Icc 0 T)).congr
    fun t ht => occupationDensity_eq hμ hτ₀ ht.1 hv

/-- The rate of the jumps is a continuous function of the time. -/
theorem continuousOn_jumpRate (hμ : 0 < μ) (hτ₀ : 0 < τ₀) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (jumpRate μ τ₀) (Icc 0 T) := by
  have := isProbabilityMeasure_trapMeasure hμ
  intro t ht
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => τ₀⁻¹ * (1 + T * τ₀⁻¹))
    (Eventually.of_forall fun s => ((measurable_id.div_const τ₀).mul
      (measurable_occupationDensity hμ τ₀ s)).aestronglyMeasurable) ?_
    (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [ae_trapMeasure_mem μ] with v hv
    rw [norm_mul, norm_of_nonneg (div_nonneg hv.1.le hτ₀.le),
      norm_of_nonneg (occupationDensity_nonneg _ _ _ _)]
    refine mul_le_mul ?_ ((occupationDensity_le hμ hτ₀ hs.1 hv.1.le).trans ?_)
      (occupationDensity_nonneg _ _ _ _) (inv_nonneg.mpr hτ₀.le)
    · rw [← one_div]
      exact div_le_div_of_nonneg_right hv.2 hτ₀.le
    · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hs.2 (inv_nonneg.mpr hτ₀.le))
  · filter_upwards [ae_trapMeasure_mem μ] with v hv
    exact (continuousOn_occupationDensity hμ hτ₀ hv.1.le hT t ht).const_mul _

/-- **The equation of the trap model**: `∂_t g_t = -g_t/τ + m(t)`. -/
theorem hasDerivAt_occupationDensity (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (ht : 0 < t) (hv : 0 ≤ v) :
    HasDerivAt (fun s => occupationDensity μ τ₀ s v)
      (-(v / τ₀) * occupationDensity μ τ₀ t v + jumpRate μ τ₀ t) t := by
  have hmc : ContinuousOn (jumpRate μ τ₀) (Ioo 0 (t + 1)) :=
    (continuousOn_jumpRate hμ hτ₀ (by linarith : (0 : ℝ) ≤ t + 1)).mono Ioo_subset_Icc_self
  have htm : t ∈ Ioo 0 (t + 1) := ⟨ht, lt_add_one t⟩
  have hfc : ContinuousOn (fun x => exp (v / τ₀ * x) * jumpRate μ τ₀ x) (Ioo 0 (t + 1)) :=
    (Continuous.continuousOn (by fun_prop)).mul hmc
  have hI : HasDerivAt (fun s => ∫ x in (0 : ℝ)..s, exp (v / τ₀ * x) * jumpRate μ τ₀ x)
      (exp (v / τ₀ * t) * jumpRate μ τ₀ t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_exp_mul_jumpRate hμ hτ₀ v le_rfl ht.le)
      (hfc.stronglyMeasurableAtFilter isOpen_Ioo t htm)
      (hfc.continuousAt (isOpen_Ioo.mem_nhds htm))
  have hexp : HasDerivAt (fun s => exp (-(v / τ₀ * s))) (exp (-(v / τ₀ * t)) * -(v / τ₀)) t := by
    have h := (((hasDerivAt_id t).const_mul (v / τ₀)).fun_neg).exp
    simpa only [id, mul_one] using h
  have h := hexp.mul (hI.const_add 1)
  have hee : exp (-(v / τ₀ * t)) * exp (v / τ₀ * t) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [occupationDensity_eq hμ hτ₀ ht.le hv]
    linear_combination jumpRate μ τ₀ t * hee
  · filter_upwards [Ioi_mem_nhds ht] with s hs
    exact occupationDensity_eq hμ hτ₀ (le_of_lt hs) hv

/-! ### The rate of the jumps decreases -/

/-- `∫ g_a g_b / τ dP`. -/
private noncomputable def pairing (μ τ₀ a b : ℝ) : ℝ :=
  ∫ v, v / τ₀ * (occupationDensity μ τ₀ a v * occupationDensity μ τ₀ b v) ∂trapMeasure μ

private theorem measurable_pairing_integrand (hμ : 0 < μ) (τ₀ a b : ℝ) :
    Measurable fun v =>
      v / τ₀ * (occupationDensity μ τ₀ a v * occupationDensity μ τ₀ b v) :=
  (measurable_id.div_const τ₀).mul
    ((measurable_occupationDensity hμ τ₀ a).mul (measurable_occupationDensity hμ τ₀ b))

private theorem norm_rate_mul_le (hμ : 0 < μ) (hτ₀ : 0 < τ₀) {T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hv : v ∈ Ioc (0 : ℝ) 1) :
    ‖v / τ₀‖ ≤ τ₀⁻¹ ∧ ‖occupationDensity μ τ₀ t v‖ ≤ 1 + T * τ₀⁻¹ := by
  constructor
  · rw [norm_of_nonneg (div_nonneg hv.1.le hτ₀.le), ← one_div]
    exact div_le_div_of_nonneg_right hv.2 hτ₀.le
  · rw [norm_of_nonneg (occupationDensity_nonneg _ _ _ _)]
    exact (occupationDensity_le hμ hτ₀ ht hv.1.le).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right htT (inv_nonneg.mpr hτ₀.le)))

private theorem continuousOn_pairing (hμ : 0 < μ) (hτ₀ : 0 < τ₀) {T : ℝ} (hT : 0 ≤ T)
    {a b : ℝ → ℝ} {s : Set ℝ} (ha : ContinuousOn a s) (hb : ContinuousOn b s)
    (has : MapsTo a s (Icc 0 T)) (hbs : MapsTo b s (Icc 0 T)) :
    ContinuousOn (fun x => pairing μ τ₀ (a x) (b x)) s := by
  have := isProbabilityMeasure_trapMeasure hμ
  intro x hx
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ => τ₀⁻¹ * ((1 + T * τ₀⁻¹) * (1 + T * τ₀⁻¹)))
    (Eventually.of_forall fun y =>
      (measurable_pairing_integrand hμ τ₀ _ _).aestronglyMeasurable) ?_ (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy
    filter_upwards [ae_trapMeasure_mem μ] with v hv
    have h1 := norm_rate_mul_le hμ hτ₀ (has hy).1 (has hy).2 hv
    have h2 := norm_rate_mul_le hμ hτ₀ (hbs hy).1 (hbs hy).2 hv
    rw [norm_mul, norm_mul]
    exact mul_le_mul h1.1 (mul_le_mul h1.2 h2.2 (norm_nonneg _) (by positivity))
      (by positivity) (inv_nonneg.mpr hτ₀.le)
  · filter_upwards [ae_trapMeasure_mem μ] with v hv
    have hg := continuousOn_occupationDensity hμ hτ₀ hv.1.le hT
    exact (((hg.comp ha has) x hx).mul ((hg.comp hb hbs) x hx)).const_mul _

/-- The derivative of `pairing` along times that move with the speeds `α` and `β`. -/
private theorem hasDerivAt_pairing (hμ : 0 < μ) (hτ₀ : 0 < τ₀) {a b : ℝ → ℝ} {α β x : ℝ}
    {s : Set ℝ} {T : ℝ} (hs : s ∈ 𝓝 x) (ha : ∀ y ∈ s, a y ∈ Ioo 0 T)
    (hb : ∀ y ∈ s, b y ∈ Ioo 0 T) (had : ∀ y ∈ s, HasDerivAt a α y)
    (hbd : ∀ y ∈ s, HasDerivAt b β y) :
    HasDerivAt (fun y => pairing μ τ₀ (a y) (b y))
      (∫ v, v / τ₀ * ((-(v / τ₀) * occupationDensity μ τ₀ (a x) v + jumpRate μ τ₀ (a x)) * α
          * occupationDensity μ τ₀ (b x) v + occupationDensity μ τ₀ (a x) v
          * ((-(v / τ₀) * occupationDensity μ τ₀ (b x) v + jumpRate μ τ₀ (b x)) * β))
        ∂trapMeasure μ) x := by
  have := isProbabilityMeasure_trapMeasure hμ
  have hxs : x ∈ s := mem_of_mem_nhds hs
  set C : ℝ := 1 + T * τ₀⁻¹ with hC
  set D : ℝ := τ₀⁻¹ * C + τ₀⁻¹ with hD
  have hT0 : 0 ≤ T := ((ha x hxs).1.trans (ha x hxs).2).le
  have hC0 : 0 ≤ C := by positivity
  have hD0 : 0 ≤ D := by positivity
  set g := occupationDensity μ τ₀ with hg
  set d : ℝ → ℝ → ℝ := fun t v => -(v / τ₀) * g t v + jumpRate μ τ₀ t with hd
  have hdm : ∀ t, Measurable (d t) := fun t =>
    ((measurable_id.div_const τ₀).neg.mul (measurable_occupationDensity hμ τ₀ t)).add_const _
  have hdb : ∀ t ∈ Ioo (0 : ℝ) T, ∀ v ∈ Ioc (0 : ℝ) 1, ‖d t v‖ ≤ D := fun t ht v hv => by
    have h := norm_rate_mul_le hμ hτ₀ ht.1.le ht.2.le hv
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_neg]
      exact mul_le_mul h.1 h.2 (norm_nonneg _) (inv_nonneg.mpr hτ₀.le)
    · rw [norm_of_nonneg (jumpRate_nonneg hτ₀ _ _)]
      exact jumpRate_le hμ hτ₀ ht.1.le
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := trapMeasure μ)
    (F := fun y v => v / τ₀ * (g (a y) v * g (b y) v))
    (F' := fun y v => v / τ₀ * (d (a y) v * α * g (b y) v + g (a y) v * (d (b y) v * β)))
    (bound := fun _ => τ₀⁻¹ * (D * ‖α‖ * C + C * (D * ‖β‖))) hs
    (Eventually.of_forall fun y => (measurable_pairing_integrand hμ τ₀ _ _).aestronglyMeasurable)
    ?_ ?_ ?_ (integrable_const _) ?_).2
  · refine Integrable.of_bound (measurable_pairing_integrand hμ τ₀ _ _).aestronglyMeasurable
      (τ₀⁻¹ * (C * C)) ?_
    filter_upwards [ae_trapMeasure_mem μ] with v hv
    have h1 := norm_rate_mul_le hμ hτ₀ (ha x hxs).1.le (ha x hxs).2.le hv
    have h2 := norm_rate_mul_le hμ hτ₀ (hb x hxs).1.le (hb x hxs).2.le hv
    rw [norm_mul, norm_mul]
    exact mul_le_mul h1.1 (mul_le_mul h1.2 h2.2 (norm_nonneg _) hC0) (by positivity)
      (inv_nonneg.mpr hτ₀.le)
  · refine Measurable.aestronglyMeasurable ((measurable_id.div_const τ₀).mul ?_)
    exact (((hdm _).mul_const _).mul (measurable_occupationDensity hμ τ₀ _)).add
      ((measurable_occupationDensity hμ τ₀ _).mul ((hdm _).mul_const _))
  · filter_upwards [ae_trapMeasure_mem μ] with v hv y hy
    have h1 := norm_rate_mul_le hμ hτ₀ (ha y hy).1.le (ha y hy).2.le hv
    have h2 := norm_rate_mul_le hμ hτ₀ (hb y hy).1.le (hb y hy).2.le hv
    rw [norm_mul]
    refine mul_le_mul h1.1 ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _)
      (inv_nonneg.mpr hτ₀.le)
    · rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hdb _ (ha y hy) v hv) (norm_nonneg _)) h2.2
        (norm_nonneg _) (by positivity)
    · rw [norm_mul, norm_mul]
      exact mul_le_mul h1.2 (mul_le_mul_of_nonneg_right (hdb _ (hb y hy) v hv) (norm_nonneg _))
        (by positivity) hC0
  · filter_upwards [ae_trapMeasure_mem μ] with v hv y hy
    have h1 := (hasDerivAt_occupationDensity hμ hτ₀ (ha y hy).1 hv.1.le).comp y (had y hy)
    have h2 := (hasDerivAt_occupationDensity hμ hτ₀ (hb y hy).1 hv.1.le).comp y (hbd y hy)
    exact (h1.mul h2).const_mul _

/-- `m(a+b) = ∫ g_a g_b / τ dP`. -/
private theorem pairing_eq_jumpRate (hμ : 0 < μ) (hτ₀ : 0 < τ₀) {T : ℝ} (hT : 0 ≤ T) {a : ℝ}
    (ha : a ∈ Icc 0 T) : pairing μ τ₀ a (T - a) = jumpRate μ τ₀ T := by
  have := isProbabilityMeasure_trapMeasure hμ
  have h0 : pairing μ τ₀ 0 (T - 0) = jumpRate μ τ₀ T := by
    refine integral_congr_ae ?_
    filter_upwards [ae_trapMeasure_mem μ] with v hv
    rw [occupationDensity_zero hμ hτ₀ hv.1.le, one_mul, sub_zero]
  rw [← h0]
  have hmaps : MapsTo (fun x => T - x) (Icc 0 T) (Icc 0 T) := fun x hx =>
    ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
  have hcont : ContinuousOn (fun x => pairing μ τ₀ x (T - x)) (Icc 0 T) :=
    continuousOn_pairing hμ hτ₀ hT continuousOn_id (by fun_prop) (mapsTo_id _) hmaps
  have hder : ∀ x ∈ Ioo 0 T, HasDerivAt (fun x => pairing μ τ₀ x (T - x)) 0 x := by
    intro x hx
    have hmem : ∀ y ∈ Ioo (0 : ℝ) T, T - y ∈ Ioo 0 T := fun y hy =>
      ⟨sub_pos.mpr hy.2, sub_lt_self _ hy.1⟩
    have h := hasDerivAt_pairing hμ hτ₀ (a := fun y => y) (b := fun y => T - y) (α := 1)
      (β := -1) (T := T) (isOpen_Ioo.mem_nhds hx) (fun y hy => hy) hmem
      (fun y _ => hasDerivAt_id y) (fun y _ => by simpa using (hasDerivAt_id y).const_sub T)
    refine h.congr_deriv ?_
    have hx' := hmem x hx
    have h1 := (integrable_rate_mul hμ hτ₀ hx'.1.le).const_mul (jumpRate μ τ₀ x)
    have h2 := (integrable_rate_mul hμ hτ₀ hx.1.le).const_mul (jumpRate μ τ₀ (T - x))
    have h3 : ∫ v, (jumpRate μ τ₀ x * (v / τ₀ * occupationDensity μ τ₀ (T - x) v)
        - jumpRate μ τ₀ (T - x) * (v / τ₀ * occupationDensity μ τ₀ x v)) ∂trapMeasure μ = 0 := by
      rw [integral_sub h1 h2, integral_const_mul, integral_const_mul, ← jumpRate, ← jumpRate,
        mul_comm, sub_self]
    rw [← h3]
    exact integral_congr_ae (ae_of_all _ fun v => by ring)
  have h := constant_of_has_deriv_right_zero (f := fun x => pairing μ τ₀ x (T - x)) (a := 0)
    (b := T) hcont
  rcases hT.eq_or_lt with rfl | hT'
  · rw [show a = 0 from le_antisymm ha.2 ha.1]
  -- the derivative vanishes inside, hence the function is constant
  have hconst : ∀ x ∈ Ioo 0 T, ∀ y ∈ Ioo 0 T,
      pairing μ τ₀ x (T - x) = pairing μ τ₀ y (T - y) := fun x hx y hy =>
    (convex_Ioo 0 T).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun z hz => (hder z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => by
        rw [fderivWithin_of_isOpen isOpen_Ioo hz, (hder z hz).hasFDerivAt.fderiv]
        simp) hx hy
  have hmid : T / 2 ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
  have hext : EqOn (fun x => pairing μ τ₀ x (T - x))
      (fun _ => pairing μ τ₀ (T / 2) (T - T / 2)) (Icc 0 T) :=
    EqOn.of_subset_closure (fun x hx => hconst x hx _ hmid) hcont continuousOn_const
      Ioo_subset_Icc_self (closure_Ioo hT'.ne).ge
  exact (hext ha).trans (hext (left_mem_Icc.mpr hT)).symm

/-- **The rate of the jumps decreases with time**, at every temperature. -/
theorem antitoneOn_jumpRate (hμ : 0 < μ) (hτ₀ : 0 < τ₀) :
    AntitoneOn (jumpRate μ τ₀) (Ici 0) := by
  have := isProbabilityMeasure_trapMeasure hμ
  intro s (hs : 0 ≤ s) t (ht : 0 ≤ t) hst
  set T := t with hT
  have hmaps : MapsTo (fun x : ℝ => x) (Icc 0 T) (Icc 0 T) := mapsTo_id _
  have hcont : ContinuousOn (fun x => pairing μ τ₀ x x) (Icc 0 T) :=
    continuousOn_pairing hμ hτ₀ ht continuousOn_id continuousOn_id hmaps hmaps
  have hrep : ∀ u, 0 ≤ u → jumpRate μ τ₀ u = pairing μ τ₀ (u / 2) (u / 2) := fun u hu => by
    rw [← pairing_eq_jumpRate hμ hτ₀ hu (a := u / 2) ⟨by linarith, by linarith⟩, sub_half]
  have hanti : AntitoneOn (fun x => pairing μ τ₀ x x) (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hcont
      (f' := fun x => 2 * (jumpRate μ τ₀ x ^ 2
        - ∫ v, (v / τ₀ * occupationDensity μ τ₀ x v) ^ 2 ∂trapMeasure μ)) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx ⊢
      have h := hasDerivAt_pairing hμ hτ₀ (a := fun y => y) (b := fun y => y) (α := 1) (β := 1)
        (T := T) (isOpen_Ioo.mem_nhds hx) (fun y hy => hy) (fun y hy => hy)
        (fun y _ => hasDerivAt_id y) (fun y _ => hasDerivAt_id y)
      refine (h.congr_deriv ?_).hasDerivWithinAt
      have h1 := integrable_rate_mul hμ hτ₀ hx.1.le
      have h2 : Integrable (fun v => (v / τ₀ * occupationDensity μ τ₀ x v) ^ 2) (trapMeasure μ) := by
        refine Integrable.of_bound (((measurable_id.div_const τ₀).mul
          (measurable_occupationDensity hμ τ₀ x)).pow_const 2).aestronglyMeasurable
          ((τ₀⁻¹ * (1 + x * τ₀⁻¹)) ^ 2) ?_
        filter_upwards [ae_trapMeasure_mem μ] with v hv
        have h := norm_rate_mul_le hμ hτ₀ hx.1.le le_rfl hv
        rw [norm_pow, norm_mul]
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul h.1 h.2 (norm_nonneg _) (inv_nonneg.mpr hτ₀.le)) 2
      have h3 : ∫ v, (2 * jumpRate μ τ₀ x * (v / τ₀ * occupationDensity μ τ₀ x v)
          - 2 * (v / τ₀ * occupationDensity μ τ₀ x v) ^ 2) ∂trapMeasure μ
          = 2 * (jumpRate μ τ₀ x ^ 2
            - ∫ v, (v / τ₀ * occupationDensity μ τ₀ x v) ^ 2 ∂trapMeasure μ) := by
        rw [integral_sub (h1.const_mul _) (h2.const_mul _), integral_const_mul,
          integral_const_mul, ← jumpRate]
        ring
      rw [← h3]
      exact integral_congr_ae (ae_of_all _ fun v => by ring)
    · intro x hx
      rw [interior_Icc] at hx
      have h1 := integrable_rate_mul hμ hτ₀ hx.1.le
      have hL : MemLp (fun v => v / τ₀ * occupationDensity μ τ₀ x v) 2 (trapMeasure μ) := by
        refine MemLp.of_bound ((measurable_id.div_const τ₀).mul
          (measurable_occupationDensity hμ τ₀ x)).aestronglyMeasurable
          (τ₀⁻¹ * (1 + x * τ₀⁻¹)) ?_
        filter_upwards [ae_trapMeasure_mem μ] with v hv
        have h := norm_rate_mul_le hμ hτ₀ hx.1.le le_rfl hv
        rw [norm_mul]
        exact mul_le_mul h.1 h.2 (norm_nonneg _) (inv_nonneg.mpr hτ₀.le)
      have hvar := variance_nonneg (fun v => v / τ₀ * occupationDensity μ τ₀ x v) (trapMeasure μ)
      rw [variance_eq_sub hL] at hvar
      simp only [Pi.pow_apply] at hvar
      rw [← jumpRate] at hvar
      linarith
  rw [hrep s hs, hrep T ht]
  exact hanti ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)

end PhysicsMath.StatisticalMechanics.GlassyDynamics
