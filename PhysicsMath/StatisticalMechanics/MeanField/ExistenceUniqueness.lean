module

public import PhysicsMath.StatisticalMechanics.MeanField.Dobrushin

/-!
# Existence and uniqueness of the solutions of the Vlasov equation

For every probability measure `μ₀` on phase space with finite first moment there is exactly one
solution of the Vlasov equation with a Lipschitz continuous force that starts in `μ₀`, for all
times. Existence is by Picard's iteration of the characteristic flow itself. Uniqueness holds in
the class of solutions carried by their characteristics (`IsVlasovSolution`): the flow is unique at
every point of phase space. Uniqueness among all weak solutions is not proved.

## Main results
- `exists_isCharacteristicFlow`
- `IsCharacteristicFlow.unique`
- `existsUnique_isVlasovSolution`

## References
- W. Braun, K. Hepp, *The Vlasov dynamics and its fluctuations in the 1/N limit of interacting
  classical particles*, Commun. Math. Phys. **56** (1977) 101
- R. L. Dobrushin, *Vlasov equations*, Funct. Anal. Appl. **13** (1979) 115
-/

@[expose] public section

open MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology NNReal ENNReal

namespace PhysicsMath.StatisticalMechanics.MeanField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E]

variable {K : E → E} {L : ℝ≥0} {μ₀ : Measure (E × E)} [IsProbabilityMeasure μ₀]

/-- **Existence of the characteristic flow** for all times. -/
theorem exists_isCharacteristicFlow (hK : LipschitzWith L K)
    (hμ : Integrable (fun z => ‖z‖) μ₀) : ∃ Z, IsCharacteristicFlow K μ₀ Z := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  set m : ℝ := ∫ w, (1 + ‖w‖) ∂μ₀ with hm
  have hm0 : 0 ≤ m := integral_nonneg fun w => by positivity
  have h1 : Integrable (fun w : E × E => 1 + ‖w‖) μ₀ := (integrable_const _).add hμ
  -- the force along a map of at most linear growth
  have hint : ∀ Y : E × E → E × E, IsLinearGrowthMap Y → ∀ x,
      Integrable (fun w => K (x - (Y w).1)) μ₀ := by
    intro Y ⟨hY, C, hC⟩ x
    refine integrable_force hK hY.measurable.fst ?_ x
    refine (h1.const_mul C).mono' hY.fst.norm.aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [norm_norm]
    exact (norm_fst_le _).trans (hC w)
  set B : ℝ → (E × E → E × E) → E × E → E × E := fun _ Y z =>
    ((Y z).2, ∫ w, K ((Y z).1 - (Y w).1) ∂μ₀) with hB
  have hfield : IsLipschitzField B (max 1 (L * (1 + m))) := by
    refine ⟨le_trans zero_le_one (le_max_left _ _), fun _ Y Y' hY hY' c h z => ?_,
      fun _ => ?_, fun Z hZ => ?_⟩
    · have hc : 0 ≤ c := by
        have := (norm_nonneg _).trans (h 0)
        simpa using this
      have hz : 0 ≤ c * (1 + ‖z‖) := by positivity
      rw [hB, Prod.norm_def]
      refine max_le ?_ ?_
      · have h2 : ‖(Y z).2 - (Y' z).2‖ ≤ c * (1 + ‖z‖) :=
          (norm_snd_le (Y z - Y' z)).trans (h z)
        refine h2.trans ?_
        rw [mul_assoc]
        exact le_mul_of_one_le_left hz (le_max_left _ _)
      · change ‖(∫ w, K ((Y z).1 - (Y w).1) ∂μ₀) - ∫ w, K ((Y' z).1 - (Y' w).1) ∂μ₀‖ ≤ _
        rw [← integral_sub (hint Y hY _) (hint Y' hY' _)]
        have hle : ∀ w, ‖K ((Y z).1 - (Y w).1) - K ((Y' z).1 - (Y' w).1)‖
            ≤ L * (c * (1 + ‖z‖)) + L * c * (1 + ‖w‖) := by
          intro w
          refine (hK.norm_sub_le _ _).trans ?_
          rw [mul_assoc, ← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ L.2
          rw [sub_sub_sub_comm]
          exact (norm_sub_le _ _).trans (add_le_add ((norm_fst_le (Y z - Y' z)).trans (h z))
            ((norm_fst_le (Y w - Y' w)).trans (h w)))
        refine (norm_integral_le_of_norm_le ((integrable_const _).add (h1.const_mul _))
          (ae_of_all _ hle)).trans ?_
        simp only [Pi.add_apply]
        rw [integral_add (integrable_const _) (h1.const_mul _), integral_const,
          probReal_univ, one_smul, integral_const_mul, ← hm]
        have h3 : L * c * m ≤ L * c * m * (1 + ‖z‖) :=
          le_mul_of_one_le_right (mul_nonneg (mul_nonneg L.2 hc) hm0)
            (le_add_of_nonneg_right (norm_nonneg _))
        calc (L : ℝ) * (c * (1 + ‖z‖)) + L * c * m ≤ L * (1 + m) * c * (1 + ‖z‖) := by
              nlinarith
          _ ≤ max 1 (L * (1 + m)) * c * (1 + ‖z‖) := by
              gcongr
              exact le_max_right _ _
    · refine ⟨1 + ‖K 0‖ + L * (1 + m), by positivity, fun _ _ z => ?_⟩
      have hz : (1 : ℝ) ≤ 1 + ‖z‖ := le_add_of_nonneg_right (norm_nonneg _)
      rw [hB, Prod.norm_def]
      refine max_le ?_ ?_
      · have h2 : ‖z.2‖ ≤ 1 + ‖z‖ := (norm_snd_le z).trans (le_add_of_nonneg_left zero_le_one)
        refine h2.trans (le_mul_of_one_le_left (zero_le_one.trans hz) ?_)
        rw [add_assoc]
        exact le_add_of_nonneg_right (by positivity)
      · have hle : ∀ w : E × E, ‖K (z.1 - w.1)‖ ≤ (‖K 0‖ + L * ‖z‖) + L * (1 + ‖w‖) := by
          intro w
          refine (norm_force_le hK _).trans ?_
          rw [add_assoc, ← mul_add]
          gcongr
          exact (norm_sub_le _ _).trans (add_le_add (norm_fst_le _)
            ((norm_fst_le _).trans (le_add_of_nonneg_left zero_le_one)))
        refine (norm_integral_le_of_norm_le ((integrable_const _).add (h1.const_mul _))
          (ae_of_all _ hle)).trans ?_
        simp only [Pi.add_apply]
        rw [integral_add (integrable_const _) (h1.const_mul _), integral_const,
          probReal_univ, one_smul, integral_const_mul, ← hm]
        have hLm : 0 ≤ (L : ℝ) * m := mul_nonneg L.2 hm0
        nlinarith [norm_nonneg z, norm_nonneg (K 0), L.coe_nonneg,
          mul_nonneg (norm_nonneg (K 0)) (norm_nonneg z), mul_nonneg hLm (norm_nonneg z)]
    · have hcont := hZ.continuous
      refine (hcont.snd).prodMk ?_
      change Continuous fun p : ℝ × E × E =>
        ∫ w, K ((Z p.1 p.2).1 - (Z p.1 w).1) ∂μ₀
      rw [continuous_iff_continuousAt]
      intro p
      obtain ⟨C, hC, hb⟩ := hZ.growth (|p.1| + 1)
      have hn : Ioo (-(|p.1| + 1)) (|p.1| + 1) ×ˢ Metric.ball p.2 1 ∈ 𝓝 p :=
        prod_mem_nhds (Ioo_mem_nhds (abs_lt.1 (lt_add_one _)).1 (abs_lt.1 (lt_add_one _)).2)
          (Metric.ball_mem_nhds _ one_pos)
      refine continuousAt_of_dominated (bound := fun w =>
        ‖K 0‖ + L * (C * (1 + (‖p.2‖ + 1)) + C * (1 + ‖w‖))) ?_ ?_ ?_ ?_
      · refine Eventually.of_forall fun q => ?_
        exact (hK.continuous.measurable.comp (measurable_const.sub
          (hZ.continuous_apply q.1).measurable.fst)).aestronglyMeasurable
      · filter_upwards [hn] with q hq
        refine ae_of_all _ fun w => (norm_force_le hK _).trans ?_
        gcongr
        have ht : |q.1| ≤ |p.1| + 1 := (abs_lt.2 hq.1).le
        refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_fst_le _).trans (hb _ ht w)))
        refine (norm_fst_le _).trans ((hb _ ht q.2).trans ?_)
        have := mem_ball_iff_norm.1 hq.2
        gcongr
        linarith [norm_le_norm_add_norm_sub' q.2 p.2]
      · exact (integrable_const _).add
          (((integrable_const _).add (h1.const_mul _)).const_mul _)
      · refine ae_of_all _ fun w => (hK.continuous.comp (Continuous.sub ?_ ?_)).continuousAt
        · exact hcont.fst
        · exact continuous_fst.comp ((hZ.continuous_time w).comp continuous_fst)
  obtain ⟨Z, hZ, h0, hd⟩ := exists_isTame_solution hfield
  refine ⟨Z, h0, fun t => (hZ.continuous_apply t).measurable, fun T => ?_, fun z t => ?_⟩
  · obtain ⟨C, hC, hb⟩ := hZ.growth T
    have hi : ∀ t, |t| ≤ T → Integrable (fun w => ‖Z t w‖) μ₀ := fun t ht =>
      (h1.const_mul C).mono' (hZ.continuous_apply t).norm.aestronglyMeasurable
        (ae_of_all _ fun w => by
          rw [norm_norm]
          exact hb t ht w)
    refine ⟨∫ w, C * (1 + ‖w‖) ∂μ₀, fun t ht => ⟨hi t ht, ?_⟩⟩
    exact integral_mono (hi t ht) (h1.const_mul C) (hb t ht)
  · have h := hd z t
    have he : B t (Z t) z = vlasovField K (μ₀.map (Z t)) (Z t z) := by
      rw [hB, vlasovField, meanForce_map hK.continuous (hZ.continuous_apply t).measurable]
    rwa [he] at h

/-- **Uniqueness of the characteristic flow**, at every point of phase space. -/
theorem IsCharacteristicFlow.unique (hK : LipschitzWith L K) {Z Y : ℝ → E × E → E × E}
    (hZ : IsCharacteristicFlow K μ₀ Z) (hY : IsCharacteristicFlow K μ₀ Y) : Z = Y := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  -- the two flows agree almost everywhere, by the estimate with the diagonal coupling
  have hae : ∀ t, Z t =ᵐ[μ₀] Y t := by
    intro t
    have hd : Measurable fun x : E × E => (x, x) := measurable_id.prodMk measurable_id
    have hcont : Continuous fun p : (E × E) × (E × E) => ‖p.1 - p.2‖ :=
      (continuous_fst.sub continuous_snd).norm
    have h₁ : (μ₀.map fun x => (x, x)).fst = μ₀ := by
      rw [Measure.fst, Measure.map_map measurable_fst hd]
      exact Measure.map_id
    have h₂ : (μ₀.map fun x => (x, x)).snd = μ₀ := by
      rw [Measure.snd, Measure.map_map measurable_snd hd]
      exact Measure.map_id
    have h := integral_dist_flow_le hK hZ hY _ h₁ h₂ t
    have h0 : ∫ p, ‖p.1 - p.2‖ ∂(μ₀.map fun x => (x, x)) = 0 := by
      rw [integral_map hd.aemeasurable hcont.aestronglyMeasurable]
      simp
    rw [h0, zero_mul] at h
    have hm : Continuous fun p : (E × E) × (E × E) => ‖Z t p.1 - Y t p.2‖ :=
      ((((hZ.isTame hK).continuous_apply t).comp continuous_fst).sub
        (((hY.isTame hK).continuous_apply t).comp continuous_snd)).norm
    have hi := h.1
    rw [integrable_map_measure hm.aestronglyMeasurable hd.aemeasurable] at hi
    have h2 := h.2
    rw [integral_map hd.aemeasurable hm.aestronglyMeasurable] at h2
    have h3 := (integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) hi).1
      (le_antisymm h2 (integral_nonneg fun _ => norm_nonneg _))
    filter_upwards [h3] with x hx
    exact sub_eq_zero.1 (norm_eq_zero.1 hx)
  -- hence they carry the same distributions, so both solve the same differential equation
  funext t z
  have hmap : ∀ t, μ₀.map (Z t) = μ₀.map (Y t) := fun t => Measure.map_congr (hae t)
  have h := ODE_solution_unique_univ (v := fun s y => vlasovField K (μ₀.map (Z s)) y)
    (s := fun _ => Set.univ) (K := max 1 L) (f := fun s => Z s z) (g := fun s => Y s z)
    (t₀ := 0) (fun s => (hZ.lipschitzWith_vlasovField hK s).lipschitzOnWith)
    (fun s => ⟨hZ.hasDerivAt z s, mem_univ _⟩)
    (fun s => ⟨by rw [hmap s]; exact hY.hasDerivAt z s, mem_univ _⟩)
    (by rw [hZ.initial, hY.initial])
  exact congrFun h t

/-- Two solutions with the same initial distribution are the same. -/
theorem IsVlasovSolution.unique (hK : LipschitzWith L K) {μ ν : ℝ → Measure (E × E)}
    [IsProbabilityMeasure (μ 0)] (hμ : IsVlasovSolution K μ) (hν : IsVlasovSolution K ν)
    (h : μ 0 = ν 0) : μ = ν := by
  obtain ⟨Z, hZ, hZμ⟩ := hμ
  obtain ⟨Y, hY, hYν⟩ := hν
  rw [← h] at hY hYν
  funext t
  rw [hZμ t, hYν t, hZ.unique hK hY]

/-- **Existence and uniqueness** of the solution of the Vlasov equation, for all times, for every
initial probability distribution with finite first moment. -/
theorem existsUnique_isVlasovSolution (hK : LipschitzWith L K)
    (hμ : Integrable (fun z => ‖z‖) μ₀) :
    ∃! μ : ℝ → Measure (E × E), μ 0 = μ₀ ∧ IsVlasovSolution K μ := by
  obtain ⟨Z, hZ⟩ := exists_isCharacteristicFlow hK hμ
  have h0 : μ₀.map (Z 0) = μ₀ := by
    have : Z 0 = id := funext hZ.initial
    rw [this, Measure.map_id]
  have hsol : IsVlasovSolution K fun t => μ₀.map (Z t) :=
    ⟨Z, by simp only [h0]; exact hZ, fun t => by simp only [h0]⟩
  refine ⟨fun t => μ₀.map (Z t), ⟨h0, hsol⟩, fun ν ⟨hν0, hν⟩ => ?_⟩
  have : IsProbabilityMeasure (ν 0) := by rw [hν0]; infer_instance
  exact hν.unique hK hsol (by rw [hν0, h0])

end PhysicsMath.StatisticalMechanics.MeanField
