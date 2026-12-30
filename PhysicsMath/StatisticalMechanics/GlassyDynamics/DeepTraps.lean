module

public import PhysicsMath.StatisticalMechanics.GlassyDynamics.JumpNumber

/-!
# The system goes on sinking into deeper traps

Below the glass transition the depth `E(t_w)` of the trap that is occupied at the time `t_w` grows
like `T log t_w`: `E(t_w)/(T log t_w) → 1` in probability. There is no stationary state at any late
time.

## Physical assumptions (inputs that describe the system)
Those of `Renewal`. The depth of a trap with `v = τ₀/τ` is `E = -T log v`.

## Main definitions
- `occupiedDepth T τ₀ t_w`

## Main results
- `tendsto_occupiedDepth_div_log`

## References
- C. Monthus, J. P. Bouchaud, *Models of traps and glass phenomenology*, J. Phys. A: Math. Gen.
  **29**, 3847 (1996)
-/

@[expose] public section

open MeasureTheory Filter Set Real
open scoped Topology ENNReal

namespace PhysicsMath.StatisticalMechanics.GlassyDynamics

open Mathematics

variable {μ τ₀ T tw : ℝ}

/-- The depth `E = -T log v` of the trap that is occupied at the time `t_w`. -/
noncomputable def occupiedDepth (T τ₀ tw : ℝ) (ω : ℕ → ℝ × ℝ) : ℝ :=
  -(T * log (ω (jumpNumber τ₀ tw ω)).1)

/-- Almost surely the trap occupied at `t_w` is the one numbered by the jumps up to `t_w`. -/
private theorem occupied_ae_eq_stayEvent (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (htw : 0 ≤ tw)
    (A : Set ℝ) :
    {ω | (ω (jumpNumber τ₀ tw ω)).1 ∈ A} =ᵐ[walkLaw μ] stayEvent τ₀ tw 0 A := by
  refine eventuallyEqSet_iff.mpr ?_
  filter_upwards [ae_monotone_jumpTime hμ hτ₀, ae_exists_lt_jumpTime hμ hτ₀ tw]
    with ω hmono hex
  have h := jumpTime_succ_le_iff_lt_jumpNumber hmono hex
  set N := jumpNumber τ₀ tw ω with hN
  have hlow : jumpTime τ₀ N ω ≤ tw := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0]
      simpa [jumpTime] using htw
    · have := (h (N - 1)).mpr (Nat.sub_lt h0 one_pos)
      rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h0.ne')] at this
  have hup : tw < jumpTime τ₀ (N + 1) ω := lt_of_not_ge fun hc => lt_irrefl N ((h N).mp hc)
  constructor
  · exact fun hA => ⟨N, hlow, by rwa [add_zero], hA⟩
  · rintro ⟨n, h1, h2, hA⟩
    rw [add_zero] at h2
    have hn : n = N := by
      rcases lt_trichotomy n N with hlt | heq | hgt
      · exact absurd ((h n).mpr hlt) (not_le.mpr h2)
      · exact heq
      · exact absurd ((hup.trans_le (hmono (Nat.succ_le_of_lt hgt))).trans_le h1) (lt_irrefl tw)
    rw [hn] at hA
    exact hA

/-- The probability that the occupied trap has `v ∈ A`. -/
private theorem real_occupied (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (htw : 0 ≤ tw) {A : Set ℝ}
    (hA : MeasurableSet A) :
    (walkLaw μ).real {ω | (ω (jumpNumber τ₀ tw ω)).1 ∈ A}
      = ∫ x in Icc 0 tw, survivalOn μ τ₀ A (tw - x) ∂renewalMeasure μ τ₀ := by
  have := isProbabilityMeasure_trapMeasure hμ
  have hm : Measurable (survivalOn μ τ₀ A) := by
    have h : StronglyMeasurable (Function.uncurry fun u v : ℝ => exp (-(v * u / τ₀))) := by
      refine Measurable.stronglyMeasurable ?_
      unfold Function.uncurry
      fun_prop
    exact (h.integral_prod_right (ν := (trapMeasure μ).restrict A)).measurable
  rw [measureReal_def, measure_congr (occupied_ae_eq_stayEvent hμ hτ₀ htw A),
    walkLaw_stayEvent hμ hτ₀ le_rfl hA, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ => survivalOn_nonneg _ _ _ _)
      (show Measurable fun x => survivalOn μ τ₀ A (tw - x) from
        hm.comp (by fun_prop)).aestronglyMeasurable]
  simp only [add_zero]

private theorem integrableOn_survivalOn (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (tw : ℝ) (A : Set ℝ) :
    IntegrableOn (fun x => survivalOn μ τ₀ A (tw - x)) (Icc 0 tw) (renewalMeasure μ τ₀) := by
  have := isProbabilityMeasure_trapMeasure hμ
  have := isFiniteMeasure_restrict.mpr (renewalMeasure_Icc_lt_top hμ hτ₀ tw).ne
  have hm : Measurable (survivalOn μ τ₀ A) := by
    have h : StronglyMeasurable (Function.uncurry fun u v : ℝ => exp (-(v * u / τ₀))) := by
      refine Measurable.stronglyMeasurable ?_
      unfold Function.uncurry
      fun_prop
    exact (h.integral_prod_right (ν := (trapMeasure μ).restrict A)).measurable
  refine Integrable.of_bound (hm.comp (by fun_prop : Measurable fun x => tw - x)).aestronglyMeasurable
    1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have hu : 0 ≤ tw - x := sub_nonneg.mpr hx.2
  rw [norm_of_nonneg (survivalOn_nonneg _ _ _ _)]
  exact (survivalOn_le_survival hμ hτ₀ hu A).trans (survival_le_one hμ hτ₀ hu)

/-- A trap deeper than `T (1+ε) log t_w` is unlikely. -/
private theorem tendsto_occupied_deep (hμ : 0 < μ) (hμ1 : μ < 1) (hτ₀ : 0 < τ₀) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun tw => (walkLaw μ).real
      {ω | (ω (jumpNumber τ₀ tw ω)).1 ∈ Iic (tw ^ (-(1 + ε)))}) atTop (𝓝 0) := by
  have := isProbabilityMeasure_trapMeasure hμ
  have h := (tendsto_rpow_neg_atTop (mul_pos hμ hε)).mul
    (tendsto_renewalMeasure_Icc_div_rpow hμ hμ1 hτ₀)
  rw [zero_mul] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ h
  filter_upwards [eventually_ge_atTop 1] with tw htw1
  have htw : 0 < tw := zero_lt_one.trans_le htw1
  set δ := tw ^ (-(1 + ε)) with hδ
  have hδ0 : 0 ≤ δ := rpow_nonneg htw.le _
  have hδ1 : δ ≤ 1 := rpow_le_one_of_one_le_of_nonpos htw1 (by linarith)
  have := isFiniteMeasure_restrict.mpr (renewalMeasure_Icc_lt_top hμ hτ₀ tw).ne
  have hbound : ∀ x ∈ Icc 0 tw, survivalOn μ τ₀ (Iic δ) (tw - x) ≤ δ ^ μ := fun x hx => by
    have hu : 0 ≤ tw - x := sub_nonneg.mpr hx.2
    refine (integral_mono_ae (integrable_exp_trapMeasure hμ hτ₀ hu).integrableOn
      (integrable_const (1 : ℝ)) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_of_ae (ae_trapMeasure_mem μ)] with v hv
      exact (le_norm_self _).trans (norm_exp_neg_le_one hτ₀ hu hv.1.le)
    · rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, trapMeasure_Iic hμ hδ0 hδ1,
        ENNReal.toReal_ofReal (rpow_nonneg hδ0 _)]
  rw [real_occupied hμ hτ₀ htw.le measurableSet_Iic]
  refine (setIntegral_mono_on (integrableOn_survivalOn hμ hτ₀ tw _) (integrable_const _)
    measurableSet_Icc hbound).trans_eq ?_
  have hpow : δ ^ μ = tw ^ (-(μ * ε)) / tw ^ μ := by
    rw [hδ, ← rpow_mul htw.le, ← rpow_sub htw]
    congr 1
    ring
  rw [setIntegral_const, smul_eq_mul, hpow]
  ring

/-- A trap shallower than `T (1-ε) log t_w` is unlikely. -/
private theorem tendsto_occupied_shallow (hμ : 0 < μ) (hμ1 : μ < 1) (hτ₀ : 0 < τ₀) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun tw => (walkLaw μ).real
      {ω | (ω (jumpNumber τ₀ tw ω)).1 ∈ Ici (tw ^ (-(1 - ε)))}) atTop (𝓝 0) := by
  have := isProbabilityMeasure_trapMeasure hμ
  refine Metric.tendsto_nhds.mpr fun κ hκ => ?_
  -- the times shortly before `t_w`
  have hr : Tendsto (fun η : ℝ => η / (1 - η)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Tendsto (fun η : ℝ => η / (1 - η)) (𝓝 0) (𝓝 (0 / (1 - 0))) :=
        tendsto_id.div (tendsto_const_nhds.sub tendsto_id) (by norm_num)
      rw [zero_div] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)]
        with η (h0 : 0 < η) (h1 : η < 1) using div_pos h0 (sub_pos.mpr h1)
  have hH := (tendsto_agingFunction_zero hμ hμ1).comp hr
  obtain ⟨η, ⟨hηH, hη1⟩, hη0⟩ := (((hH.eventually_const_lt
    (show 1 - κ / 3 < 1 by linarith)).and (nhdsWithin_le_nhds (Iio_mem_nhds one_pos))).and
    self_mem_nhdsWithin).exists
  replace hη0 : 0 < η := hη0
  replace hη1 : η < 1 := hη1
  have h1η : 0 < 1 - η := sub_pos.mpr hη1
  set r := η / (1 - η) with hrdef
  have hr0 : 0 < r := div_pos hη0 h1η
  have hpers : ∀ᶠ tw in atTop, agingFunction μ r - κ / 3
      < persistence μ τ₀ ((1 - η) * tw) (r * ((1 - η) * tw)) :=
    ((tendsto_persistence_aging hμ hμ1 hτ₀ hr0).comp
      (tendsto_id.const_mul_atTop h1η)).eventually_const_lt (by linarith)
  -- the earlier times
  have hexp : Tendsto (fun tw : ℝ => (tw ^ ε) ^ (μ / ε) * exp (-(η / τ₀) * tw ^ ε)
      * ((renewalMeasure μ τ₀).real (Icc 0 tw) / tw ^ μ)) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (μ / ε) (η / τ₀)
      (div_pos hη0 hτ₀)).comp (tendsto_rpow_atTop hε)).mul
      (tendsto_renewalMeasure_Icc_div_rpow hμ hμ1 hτ₀)
    rwa [zero_mul] at h
  filter_upwards [hpers, hexp.eventually_lt_const (show (0 : ℝ) < κ / 3 by linarith),
    eventually_gt_atTop 0] with tw hp he htw
  rw [Real.dist_0_eq_abs, abs_of_nonneg measureReal_nonneg, real_occupied hμ hτ₀ htw.le
    measurableSet_Ici]
  set δ := tw ^ (-(1 - ε)) with hδ
  set s := (1 - η) * tw with hs
  have hs0 : 0 < s := mul_pos h1η htw
  have hstw : s ≤ tw := mul_le_of_le_one_left htw.le (by linarith)
  have hrs : r * s = η * tw := by
    rw [hrdef, hs]
    field_simp
  have hsplit : Icc 0 tw = Icc 0 s ∪ Ioc s tw := (Icc_union_Ioc_eq_Icc hs0.le hstw).symm
  have hdisj : Disjoint (Icc 0 s) (Ioc s tw) :=
    disjoint_left.mpr fun x hx hx' => not_lt.mpr hx.2 hx'.1
  have hfull := integrableOn_survivalOn hμ hτ₀ tw univ
  have hA := integrableOn_survivalOn hμ hτ₀ tw (Ici δ)
  simp only [survivalOn_univ] at hfull
  rw [hsplit] at hfull hA ⊢
  rw [setIntegral_union hdisj measurableSet_Ioc (hA.mono_set subset_union_left)
    (hA.mono_set subset_union_right)]
  -- the total probability is `1`
  have hone : ∫ x in Icc 0 tw, survival μ τ₀ (tw - x) ∂renewalMeasure μ τ₀ = 1 := by
    have := isProbabilityMeasure_walkLaw hμ
    have h1 : persistence μ τ₀ tw 0 = 1 := by
      have h : noJump τ₀ tw 0 = univ := eq_univ_of_forall fun ω n => by
        rw [add_zero, Ioc_self]
        exact notMem_empty _
      rw [persistence, h, probReal_univ]
    rw [persistence_eq_integral hμ hτ₀ htw.le le_rfl] at h1
    simpa only [add_zero] using h1
  have hearly : ∫ x in Icc 0 s, survival μ τ₀ (tw - x) ∂renewalMeasure μ τ₀
      = persistence μ τ₀ s (r * s) := by
    rw [persistence_eq_integral hμ hτ₀ hs0.le (mul_pos hr0 hs0).le]
    have h : s + r * s = tw := by
      rw [hrs, hs]
      ring
    rw [h]
  have hlate : ∫ x in Ioc s tw, survivalOn μ τ₀ (Ici δ) (tw - x) ∂renewalMeasure μ τ₀
      ≤ 1 - persistence μ τ₀ s (r * s) := by
    have h : ∫ x in Ioc s tw, survival μ τ₀ (tw - x) ∂renewalMeasure μ τ₀
        = 1 - persistence μ τ₀ s (r * s) := by
      rw [← hone, ← hearly, hsplit, setIntegral_union hdisj measurableSet_Ioc
        (hfull.mono_set subset_union_left) (hfull.mono_set subset_union_right)]
      ring
    rw [← h]
    refine setIntegral_mono_on (hA.mono_set subset_union_right)
      (hfull.mono_set subset_union_right) measurableSet_Ioc fun x hx => ?_
    exact survivalOn_le_survival hμ hτ₀ (sub_nonneg.mpr hx.2) _
  have hfirst : ∫ x in Icc 0 s, survivalOn μ τ₀ (Ici δ) (tw - x) ∂renewalMeasure μ τ₀
      ≤ exp (-(η / τ₀) * tw ^ ε) * (renewalMeasure μ τ₀).real (Icc 0 tw) := by
    have := isFiniteMeasure_restrict.mpr (renewalMeasure_Icc_lt_top hμ hτ₀ s).ne
    have hδ0 : 0 ≤ δ := rpow_nonneg htw.le _
    have hδtw : δ * tw = tw ^ ε := by
      rw [hδ]
      conv_lhs => arg 2; rw [← rpow_one tw]
      rw [← rpow_add htw]
      congr 1
      ring
    have hbound : ∀ x ∈ Icc 0 s,
        survivalOn μ τ₀ (Ici δ) (tw - x) ≤ exp (-(η / τ₀) * tw ^ ε) := fun x hx => by
      have hu : η * tw ≤ tw - x := by
        have := hx.2
        rw [hs] at this
        linarith
      have hu0 : 0 ≤ tw - x := (mul_pos hη0 htw).le.trans hu
      refine (setIntegral_mono_on (integrable_exp_trapMeasure hμ hτ₀ hu0).integrableOn
        (integrable_const (exp (-(η / τ₀) * tw ^ ε))).integrableOn measurableSet_Ici
        fun v (hv : δ ≤ v) => ?_).trans ?_
      · refine exp_le_exp.mpr ?_
        rw [← hδtw, show -(η / τ₀) * (δ * tw) = -(δ * (η * tw) / τ₀) by ring]
        refine neg_le_neg (div_le_div_of_nonneg_right ?_ hτ₀.le)
        exact mul_le_mul hv hu (mul_pos hη0 htw).le (hδ0.trans hv)
      · rw [setIntegral_const, smul_eq_mul]
        exact mul_le_of_le_one_left (exp_pos _).le measureReal_le_one
    refine (setIntegral_mono_on (hA.mono_set subset_union_left) (integrable_const _)
      measurableSet_Icc hbound).trans ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (measureReal_mono (Icc_subset_Icc le_rfl hstw)
      (renewalMeasure_Icc_lt_top hμ hτ₀ tw).ne) (exp_pos _).le
  have he' : exp (-(η / τ₀) * tw ^ ε) * (renewalMeasure μ τ₀).real (Icc 0 tw) < κ / 3 := by
    have h : (tw ^ ε) ^ (μ / ε) = tw ^ μ := by
      rw [← rpow_mul htw.le, mul_div_cancel₀ _ hε.ne']
    have h0 := (rpow_pos_of_pos htw μ).ne'
    rw [h] at he
    refine lt_of_eq_of_lt ?_ he
    field_simp
  have hH' : 1 - κ / 3 < agingFunction μ r := hηH
  rw [← hsplit] at *
  linarith

/-- **The system sinks into ever deeper traps** (below the glass transition): the depth of the trap
occupied at `t_w` obeys `E(t_w)/(T log t_w) → 1` in probability. -/
theorem tendsto_occupiedDepth_div_log (hμ : 0 < μ) (hμ1 : μ < 1) (hτ₀ : 0 < τ₀) (hT : T ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun tw => (walkLaw μ).real
      {ω | ε ≤ |occupiedDepth T τ₀ tw ω / (T * log tw) - 1|}) atTop (𝓝 0) := by
  have h := (tendsto_occupied_deep hμ hμ1 hτ₀ hε).add (tendsto_occupied_shallow hμ hμ1 hτ₀ hε)
  rw [add_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ h
  filter_upwards [eventually_gt_atTop 1] with tw htw
  have := isProbabilityMeasure_walkLaw hμ
  have htw0 : 0 < tw := zero_lt_one.trans htw
  have hlog : 0 < log tw := log_pos htw
  refine le_trans ?_ (measureReal_union_le _ _)
  rw [measureReal_def, measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [ae_walkLaw hμ] with ω hω h
  set v := (ω (jumpNumber τ₀ tw ω)).1 with hv
  have hv0 : 0 < v := (hω _).1.1
  have hq : occupiedDepth T τ₀ tw ω / (T * log tw) = -log v / log tw := by
    rw [occupiedDepth, ← mul_neg, mul_div_mul_left _ _ hT]
  replace h : ε ≤ |-log v / log tw - 1| := hq ▸ h
  rcases le_abs.mp h with h1 | h1
  · left
    change v ≤ tw ^ (-(1 + ε))
    rw [le_rpow_iff_log_le hv0 htw0]
    have h2 : 1 + ε ≤ -log v / log tw := by linarith
    rw [le_div_iff₀ hlog] at h2
    linarith
  · right
    change tw ^ (-(1 - ε)) ≤ v
    rw [rpow_le_iff_le_log htw0 hv0]
    have h2 : -log v / log tw ≤ 1 - ε := by linarith
    rw [div_le_iff₀ hlog] at h2
    linarith

end PhysicsMath.StatisticalMechanics.GlassyDynamics
