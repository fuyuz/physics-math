module

public import PhysicsMath.StatisticalMechanics.GlassyDynamics.JumpNumber
public import PhysicsMath.StatisticalMechanics.GlassyDynamics.JumpRate

/-!
# Above the glass transition there is no aging

For `T > T_g` (`μ > 1`) the rate of the jumps tends to `1/⟨τ⟩`, and the persistence tends to a
function of `t` alone, the one of equilibrium:

`Π(t_w, t) → (1/⟨τ⟩) ∫_t^∞ S(t') dt'` for `t_w → ∞`.

The proof uses that the rate of the jumps decreases (`JumpRate.lean`), so that the limit of
its mean, which follows from Karamata's theorem, is its limit. No general renewal theorem is used.

## Physical assumptions (inputs that describe the system)
Those of `Renewal`.

## Main results
- `integrableOn_and_integral_survival`: `∫₀^∞ S = ⟨τ⟩`
- `tendsto_jumpRate`: `m(t) → 1/⟨τ⟩`
- `tendsto_persistence_equilibrium`

## Not covered
The critical case `μ = 1`.

## References
- J. P. Bouchaud, *Weak ergodicity breaking and aging in disordered systems*, J. Phys. I France
  **2**, 1705 (1992)
- C. Monthus, J. P. Bouchaud, *Models of traps and glass phenomenology*, J. Phys. A: Math. Gen.
  **29**, 3847 (1996)
-/

@[expose] public section

open MeasureTheory Filter Set Real
open scoped Topology ENNReal

namespace PhysicsMath.StatisticalMechanics.GlassyDynamics

variable {μ τ₀ t : ℝ}

/-- **The mean time in a new trap is the integral of the survival function**, with
integrability. -/
theorem integrableOn_and_integral_survival (hμ : 1 < μ) (hτ₀ : 0 < τ₀) :
    IntegrableOn (survival μ τ₀) (Ioi 0) ∧ ∫ t in Ioi 0, survival μ τ₀ t = meanWait μ τ₀ := by
  have hμ0 : 0 < μ := zero_lt_one.trans hμ
  have := isProbabilityMeasure_trapMeasure hμ0
  have h : ∫⁻ t in Ioi 0, ENNReal.ofReal (survival μ τ₀ t) = ENNReal.ofReal (meanWait μ τ₀) := by
    have h1 : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (survival μ τ₀ t)
        = ∫⁻ v, ENNReal.ofReal (exp (-(v * t / τ₀))) ∂trapMeasure μ := fun t (ht : 0 < t) =>
      ofReal_integral_eq_lintegral_ofReal (integrable_exp_trapMeasure hμ0 hτ₀ ht.le)
        (ae_of_all _ fun _ => (exp_pos _).le)
    have h2 : ∀ᵐ v ∂trapMeasure μ, ∫⁻ t in Ioi 0, ENNReal.ofReal (exp (-(v * t / τ₀)))
        = ENNReal.ofReal (τ₀ / v) := by
      filter_upwards [ae_trapMeasure_mem μ] with v hv
      have ha : -(v / τ₀) < 0 := neg_lt_zero.mpr (div_pos hv.1 hτ₀)
      have h3 : ∀ t : ℝ, exp (-(v * t / τ₀)) = exp (-(v / τ₀) * t) := fun t => by
        congr 1
        ring
      simp only [h3]
      rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi ha 0)
        (ae_of_all _ fun _ => (exp_pos _).le), integral_exp_mul_Ioi ha, mul_zero, exp_zero,
        neg_div_neg_eq, one_div_div]
    rw [setLIntegral_congr_fun measurableSet_Ioi h1,
      lintegral_lintegral_swap (Measurable.aemeasurable (by
        unfold Function.uncurry
        fun_prop)), lintegral_congr_ae h2, lintegral_div_trapMeasure hμ0 hτ₀, ite_eq_left hμ]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] survival μ τ₀ :=
    ae_of_all _ (survival_nonneg μ τ₀)
  have hm := (measurable_survival hμ0 τ₀).aestronglyMeasurable (μ := volume.restrict (Ioi 0))
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal hnn).mpr (h ▸ ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm, h,
    ENNReal.toReal_ofReal (meanWait_pos hμ hτ₀).le]

/-- **Above the glass transition the rate of the jumps tends to `1/⟨τ⟩`.** -/
theorem tendsto_jumpRate (hμ : 1 < μ) (hτ₀ : 0 < τ₀) :
    Tendsto (jumpRate μ τ₀) atTop (𝓝 (meanWait μ τ₀)⁻¹) := by
  have hμ0 : 0 < μ := zero_lt_one.trans hμ
  set L := (meanWait μ τ₀)⁻¹ with hL
  set M : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, jumpRate μ τ₀ x with hM
  have hU : ∀ t, 0 ≤ t → (renewalMeasure μ τ₀).real (Icc 0 t) = 1 + M t := fun t ht => by
    have := isFiniteMeasure_restrict.mpr (renewalMeasure_Icc_lt_top hμ0 hτ₀ t).ne
    have h := setIntegral_renewalMeasure hμ0 hτ₀ ht (f := fun _ => (1 : ℝ)) (integrable_const _)
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using h
  have hmean : Tendsto (fun t => (renewalMeasure μ τ₀).real (Icc 0 t) / t) atTop (𝓝 L) :=
    tendsto_renewalMeasure_Icc_div hμ hτ₀
  have hmean' : Tendsto (fun t => M t / t) atTop (𝓝 L) := by
    have h := hmean.sub tendsto_inv_atTop_zero
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [hU t ht]
    ring
  have hanti := antitoneOn_jumpRate (μ := μ) hμ0 hτ₀
  have hint : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable (jumpRate μ τ₀) volume a b :=
    fun a b => intervalIntegrable_jumpRate hμ0 hτ₀
  -- the rate is below its mean
  have hup : ∀ t, 0 < t → jumpRate μ τ₀ t ≤ M t / t := fun t ht => by
    rw [le_div_iff₀ ht]
    have h := intervalIntegral.integral_mono_on ht.le
      (intervalIntegrable_const (c := jumpRate μ τ₀ t)) (hint 0 t le_rfl ht.le)
      fun x hx => hanti hx.1 ht.le hx.2
    rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] at h
  -- and above the limit of its mean
  have hlow : ∀ a, 0 < a → L ≤ jumpRate μ τ₀ a := fun a ha => by
    have h : Tendsto (fun t => M a / t + jumpRate μ τ₀ a * (1 - a / t)) atTop
        (𝓝 (0 + jumpRate μ τ₀ a * (1 - 0))) :=
      (tendsto_const_nhds.div_atTop tendsto_id).add
        ((tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)).const_mul _)
    rw [zero_add, sub_zero, mul_one] at h
    refine le_of_tendsto_of_tendsto hmean' h ?_
    filter_upwards [eventually_ge_atTop a, eventually_gt_atTop 0] with t hta ht
    have h1 := intervalIntegral.integral_mono_on hta (hint a t ha.le ht.le)
      (intervalIntegrable_const (c := jumpRate μ τ₀ a))
      fun x hx => hanti ha.le (ha.le.trans hx.1) hx.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hint 0 a le_rfl ha.le)
      (hint a t ha.le ht.le)
    have h3 : M t ≤ M a + (t - a) * jumpRate μ τ₀ a := by
      simp only [hM]
      linarith
    refine (div_le_div_of_nonneg_right h3 ht.le).trans_eq ?_
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmean' ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht using hlow t ht
  · filter_upwards [eventually_gt_atTop 0] with t ht using hup t ht

/-- **Above the glass transition there is no aging**: for `t_w → ∞` the persistence tends to
`(1/⟨τ⟩) ∫_t^∞ S`, a function of `t` alone. -/
theorem tendsto_persistence_equilibrium (hμ : 1 < μ) (hτ₀ : 0 < τ₀) (ht : 0 ≤ t) :
    Tendsto (fun tw => persistence μ τ₀ tw t) atTop
      (𝓝 ((meanWait μ τ₀)⁻¹ * ∫ s in Ioi t, survival μ τ₀ s)) := by
  have hμ0 : 0 < μ := zero_lt_one.trans hμ
  set L := (meanWait μ τ₀)⁻¹ with hL
  set S := survival μ τ₀ with hS
  have hSm : Measurable S := measurable_survival hμ0 τ₀
  have hSint := (integrableOn_and_integral_survival hμ hτ₀).1
  -- the persistence in terms of the rate of the jumps
  have hrep : ∀ tw, 0 ≤ tw → persistence μ τ₀ tw t = S (tw + t)
      + ∫ y in Ioi 0, (Ioc 0 tw).indicator (fun y => jumpRate μ τ₀ (tw - y) * S (t + y)) y := by
    intro tw htw
    have := isFiniteMeasure_restrict.mpr (renewalMeasure_Icc_lt_top hμ0 hτ₀ tw).ne
    have hf : IntegrableOn (fun x => S (tw + t - x)) (Icc 0 tw) (renewalMeasure μ τ₀) := by
      refine Integrable.of_bound (hSm.comp (by fun_prop)).aestronglyMeasurable 1 ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [norm_of_nonneg (survival_nonneg _ _ _)]
      exact survival_le_one hμ0 hτ₀ (by linarith [hx.2])
    rw [persistence_eq_integral hμ0 hτ₀ htw ht, setIntegral_renewalMeasure hμ0 hτ₀ htw hf,
      sub_zero, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr Ioc_subset_Ioi_self, ← intervalIntegral.integral_of_le htw]
    congr 1
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := tw)
      (fun x => jumpRate μ τ₀ x * S (tw + t - x)) tw
    rw [sub_self, sub_zero] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun y _ => ?_
    have h1 : tw + t - (tw - y) = t + y := by ring
    rw [h1]
  have h1 : Tendsto (fun tw => S (tw + t)) atTop (𝓝 0) :=
    (tendsto_survival hμ0 hτ₀).comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  have h2 : Tendsto (fun tw => ∫ y in Ioi 0,
        (Ioc 0 tw).indicator (fun y => jumpRate μ τ₀ (tw - y) * S (t + y)) y) atTop
      (𝓝 (∫ y in Ioi 0, L * S (t + y))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => τ₀⁻¹ * S y)
      (Eventually.of_forall fun tw => ?_) ?_ (hSint.const_mul _) ?_
    · refine (Measurable.indicator ?_ measurableSet_Ioc).aestronglyMeasurable
      exact ((measurable_jumpRate hμ0 τ₀).comp (by fun_prop)).mul (hSm.comp (by fun_prop))
    · refine Eventually.of_forall fun tw => ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
      have hSy : S (t + y) ≤ S y :=
        antitoneOn_survival hμ0 hτ₀ hy.le (add_nonneg ht hy.le) (le_add_of_nonneg_left ht)
      by_cases hmem : y ∈ Ioc 0 tw
      · have htwy : 0 ≤ tw - y := sub_nonneg.mpr hmem.2
        rw [indicator_of_mem hmem, norm_mul, norm_of_nonneg (jumpRate_nonneg hτ₀ _ _),
          norm_of_nonneg (survival_nonneg _ _ _)]
        exact mul_le_mul (jumpRate_le hμ0 hτ₀ htwy) hSy (survival_nonneg _ _ _)
          (inv_nonneg.mpr hτ₀.le)
      · rw [indicator_of_notMem hmem, norm_zero]
        exact mul_nonneg (inv_nonneg.mpr hτ₀.le) (survival_nonneg _ _ _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
      have h : Tendsto (fun tw => jumpRate μ τ₀ (tw - y) * S (t + y)) atTop
          (𝓝 (L * S (t + y))) := by
        refine ((tendsto_jumpRate hμ hτ₀).comp ?_).mul_const _
        exact tendsto_atTop_add_const_right _ (-y) tendsto_id
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop y] with tw htw
      rw [indicator_of_mem (show y ∈ Ioc 0 tw from ⟨hy, htw⟩)]
  have hshift : ∫ y in Ioi 0, L * S (t + y) = L * ∫ s in Ioi t, S s := by
    have h := (measurePreserving_add_left volume t).setIntegral_preimage_emb
      (measurableEmbedding_addLeft t) S (Ioi t)
    rw [preimage_const_add_Ioi, sub_self] at h
    rw [integral_const_mul, h]
  have h := h1.add h2
  rw [zero_add, hshift] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with tw htw
  exact (hrep tw htw).symm

end PhysicsMath.StatisticalMechanics.GlassyDynamics
