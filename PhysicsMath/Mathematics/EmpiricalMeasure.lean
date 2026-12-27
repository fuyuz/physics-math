module

public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.StrongLaw
public import PhysicsMath.Mathematics.TransportDistance

/-!
# Empirical measures

The empirical measure `(1/N) ∑ δ_{z_k}` of finitely many points, and the approximation of a
probability measure by the empirical measures of independent samples in the transport distance.
Pure probability theory; no physical assumption is used.

## Main definitions
- `empirical z`

## Main results
- `integral_empirical`
- `ae_tendsto_transportDist_empirical`: for almost every sequence of independent samples of a
  probability measure with finite first moment, the empirical measures converge to it in the
  transport distance
- `exists_tendsto_transportDist_empirical`

## References
- V. S. Varadarajan, *On the convergence of sample probability distributions*, Sankhyā **19**
  (1958) 23 (weak convergence of empirical measures)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace PhysicsMath.Mathematics

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {ι : Type*} [Fintype ι]

/-- The **empirical measure** `(1/N) ∑ δ_{z k}` of `N` points; it is zero if `N = 0`. -/
noncomputable def empirical (z : ι → α) : Measure α :=
  (Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ k, Measure.dirac (z k)

theorem empirical_apply (z : ι → α) {s : Set α} (hs : MeasurableSet s) :
    empirical z s = (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ k, s.indicator 1 (z k) := by
  simp [empirical, Measure.dirac_apply' _ hs]

instance [Nonempty ι] (z : ι → α) : IsProbabilityMeasure (empirical z) where
  measure_univ := by
    rw [empirical_apply z MeasurableSet.univ]
    simp [ENNReal.inv_mul_cancel]

theorem map_empirical (z : ι → α) {f : α → β} (hf : Measurable f) :
    (empirical z).map f = empirical (f ∘ z) := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hf hs, empirical_apply z (hf hs), empirical_apply _ hs]
  rfl

theorem lintegral_empirical [MeasurableSingletonClass α] (z : ι → α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂empirical z = (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ k, f (z k) := by
  simp [empirical, lintegral_smul_measure, lintegral_finsetSum_measure]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ F] in
theorem integrable_empirical [MeasurableSingletonClass α] (z : ι → α) (f : α → F) :
    Integrable f (empirical z) := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp [empirical]
  refine Integrable.smul_measure (integrable_finsetSum_measure.2 fun k _ => ?_) (by simp)
  exact integrable_dirac (by simp)

/-- `∫ f dμ^N = (1/N) ∑ f(z_k)`. -/
theorem integral_empirical [MeasurableSingletonClass α] [CompleteSpace F] (z : ι → α)
    (f : α → F) : ∫ x, f x ∂empirical z = (Fintype.card ι : ℝ)⁻¹ • ∑ k, f (z k) := by
  rw [empirical, integral_smul_measure, integral_finsetSum_measure
    fun k _ => integrable_dirac (by simp)]
  simp

/-- Moving each point gives a coupling of the empirical measures. -/
theorem transportDist_empirical_le [PseudoEMetricSpace α] [OpensMeasurableSpace α]
    [SecondCountableTopology α] [MeasurableSingletonClass α] (z w : ι → α) :
    transportDist (empirical z) (empirical w)
      ≤ (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ k, edist (z k) (w k) := by
  let _ : MeasurableSpace ι := ⊤
  have : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  have h : ∀ u : ι → α, empirical u = (empirical (id : ι → ι)).map u := fun u => by
    rw [map_empirical _ (measurable_of_finite u)]
    rfl
  rw [h z, h w]
  refine (transportDist_map_le _ (measurable_of_finite z) (measurable_of_finite w)).trans_eq ?_
  rw [lintegral_empirical]
  rfl

/-- The **strong law of large numbers** for a function of independent samples. -/
theorem ae_tendsto_average (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ}
    (hf : Measurable f) (hfi : Integrable f μ) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => μ),
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, f (ω k)) atTop
        (𝓝 (∫ x, f x ∂μ)) := by
  have hmp : ∀ i : ℕ, MeasurePreserving (fun ω : ℕ → α => ω i)
      (Measure.infinitePi fun _ => μ) μ := fun i => measurePreserving_eval_infinitePi _ i
  have hind : iIndepFun (fun (i : ℕ) (ω : ℕ → α) => f (ω i))
      (Measure.infinitePi fun _ => μ) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ => f) fun _ => hf
  have hint : Integrable (fun ω : ℕ → α => f (ω 0)) (Measure.infinitePi fun _ => μ) :=
    (hmp 0).integrable_comp_of_integrable hfi
  have hid : ∀ i, IdentDistrib (fun ω : ℕ → α => f (ω i)) (fun ω => f (ω 0))
      (Measure.infinitePi fun _ => μ) (Measure.infinitePi fun _ => μ) := by
    intro i
    refine ⟨(hf.comp (measurable_pi_apply i)).aemeasurable,
      (hf.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    have h : ∀ j : ℕ, (Measure.infinitePi fun _ => μ).map (fun ω : ℕ → α => f (ω j)) = μ.map f := by
      intro j
      have h := Measure.map_map (μ := Measure.infinitePi fun _ : ℕ => μ) hf (hmp j).measurable
      rw [(hmp j).map_eq] at h
      exact h.symm
    rw [h i, h 0]
  have hE : ∫ ω, f (ω 0) ∂Measure.infinitePi (fun _ : ℕ => μ) = ∫ x, f x ∂μ := by
    conv_rhs => rw [← (hmp 0).map_eq]
    rw [integral_map (hmp 0).measurable.aemeasurable hf.aestronglyMeasurable]
  rw [← hE]
  exact strong_law_ae _ hint (fun i j hij => hind.indepFun hij) hid

section SampleTheorem

variable {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

/-- A probability measure with finite first moment is close, in mean, to a function with finitely
many values. -/
theorem exists_simpleFunc_lintegral_edist_lt (μ : Measure E) [IsFiniteMeasure μ]
    (hμ : Integrable (fun x : E => ‖x‖) μ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ q : SimpleFunc E E, ∫⁻ x, edist x (q x) ∂μ < ε := by
  have hid : Integrable (id : E → E) μ :=
    (integrable_norm_iff aestronglyMeasurable_id).1 hμ
  have h := SimpleFunc.tendsto_approxOn_L1_eNorm (μ := μ) (f := id) (s := Set.univ) (y₀ := 0)
    measurable_id (Set.mem_univ _) (ae_of_all _ fun x => by simp)
    (by simpa only [sub_zero] using hid.hasFiniteIntegral)
  obtain ⟨n, hn⟩ := (h.eventually_lt_const (pos_iff_ne_zero.2 hε)).exists
  refine ⟨SimpleFunc.approxOn id measurable_id Set.univ 0 (Set.mem_univ _) n, ?_⟩
  refine lt_of_eq_of_lt (lintegral_congr fun x => ?_) hn
  rw [edist_comm, eDist_eq_eNorm_sub]
  rfl

variable [CompleteSpace E]

/-- **Independent samples approximate their distribution**: for almost every sequence of
independent samples of `μ`, the empirical measures converge to `μ` in the transport distance. -/
theorem ae_tendsto_transportDist_empirical (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : E => ‖x‖) μ) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => μ),
      Tendsto (fun N : ℕ => transportDist (empirical fun k : Fin N => ω k) μ) atTop (𝓝 0) := by
  classical
  have hε : ∀ m : ℕ, ∃ q : SimpleFunc E E, ∫⁻ x, edist x (q x) ∂μ < (m + 1 : ℝ≥0∞)⁻¹ :=
    fun m => exists_simpleFunc_lintegral_edist_lt μ hμ (by simp)
  choose q hq using hε
  have hdm : ∀ m, Measurable fun x => edist x (q m x) := fun m =>
    measurable_id.edist (q m).measurable
  have hdi : ∀ m, Integrable (fun x => (edist x (q m x)).toReal) μ := fun m =>
    integrable_toReal_of_lintegral_ne_top (hdm m).aemeasurable (hq m).ne_top
  have hfreq : ∀ (m : ℕ) (s : E), Measurable ((q m ⁻¹' {s}).indicator fun _ => (1 : ℝ)) :=
    fun m s => measurable_const.indicator ((q m).measurableSet_fiber s)
  have h1 : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => μ), ∀ m : ℕ,
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, (edist (ω k) (q m (ω k))).toReal)
        atTop (𝓝 (∫ x, (edist x (q m x)).toReal ∂μ)) :=
    ae_all_iff.2 fun m => ae_tendsto_average μ (hdm m).ennreal_toReal (hdi m)
  have h2 : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => μ), ∀ m : ℕ, ∀ s ∈ (q m).range,
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N,
          (q m ⁻¹' {s}).indicator (fun _ => (1 : ℝ)) (ω k))
        atTop (𝓝 (∫ x, (q m ⁻¹' {s}).indicator (fun _ => (1 : ℝ)) x ∂μ)) := by
    refine ae_all_iff.2 fun m => (eventually_all_finset _).2 fun s _ => ?_
    exact ae_tendsto_average μ (hfreq m s)
      ((integrable_const 1).indicator ((q m).measurableSet_fiber s))
  filter_upwards [h1, h2] with ω h1 h2
  -- the distance to the quantized samples, the distance between the quantized measures, and the
  -- distance from the quantized measure to `μ`
  have key : ∀ m : ℕ, ∀ δ : ℝ≥0∞, 0 < δ → ∀ᶠ N in atTop,
      transportDist (empirical fun k : Fin N => ω k) μ
        ≤ (m + 1 : ℝ≥0∞)⁻¹ + (m + 1 : ℝ≥0∞)⁻¹ + δ := by
    intro m δ hδ
    set ν : Measure E := μ.map (q m) with hν
    have : IsProbabilityMeasure ν :=
      ⟨by rw [hν, Measure.map_apply (q m).measurable MeasurableSet.univ]; simp⟩
    set S := (q m).range with hS
    set D : ℝ≥0∞ := ∑ s ∈ S, ∑ t ∈ S, edist s t with hD
    have hDtop : D ≠ ∞ := by
      simp [hD, edist_ne_top]
    have hA : ∀ᶠ N : ℕ in atTop, (N : ℝ≥0∞)⁻¹ * ∑ k : Fin N, edist (ω k) (q m (ω k))
        ≤ (m + 1 : ℝ≥0∞)⁻¹ := by
      have hlim := ENNReal.tendsto_ofReal (h1 m)
      rw [integral_toReal (hdm m).aemeasurable (ae_of_all _ fun x => edist_lt_top _ _),
        ENNReal.ofReal_toReal (hq m).ne_top] at hlim
      filter_upwards [hlim.eventually_lt_const (hq m), eventually_gt_atTop 0] with N hN hN0
      refine le_of_eq_of_le ?_ hN.le
      rw [smul_eq_mul, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_inv_of_pos (by exact_mod_cast hN0), ENNReal.ofReal_natCast,
        ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg,
        Fin.sum_univ_eq_sum_range fun k => edist (ω k) (q m (ω k))]
      simp [edist_ne_top]
    have hB : Tendsto (fun N : ℕ => D * ∑ s ∈ S,
        (empirical (fun k : Fin N => q m (ω k)) {s} - ν {s})) atTop (𝓝 0) := by
      have hterm : ∀ s ∈ S, Tendsto
          (fun N : ℕ => empirical (fun k : Fin N => q m (ω k)) {s} - ν {s}) atTop (𝓝 0) := by
        intro s hs
        have hlim := ENNReal.tendsto_ofReal (h2 m s hs)
        rw [integral_indicator_const _ ((q m).measurableSet_fiber s), smul_eq_mul, mul_one,
          ofReal_measureReal] at hlim
        have hf : Tendsto (fun N : ℕ => empirical (fun k : Fin N => q m (ω k)) {s}) atTop
            (𝓝 (ν {s})) := by
          rw [hν, Measure.map_apply (q m).measurable (measurableSet_singleton s)]
          refine hlim.congr' ?_
          filter_upwards [eventually_gt_atTop 0] with N hN0
          rw [empirical_apply _ (measurableSet_singleton s), smul_eq_mul,
            ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_inv_of_pos (by exact_mod_cast hN0), ENNReal.ofReal_natCast,
            ENNReal.ofReal_sum_of_nonneg fun _ _ => Set.indicator_nonneg (by simp) _,
            Fintype.card_fin, Fin.sum_univ_eq_sum_range
              fun k => ({s} : Set E).indicator (1 : E → ℝ≥0∞) (q m (ω k))]
          refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
          by_cases h : q m (ω k) = s <;> simp [h]
        simpa using ENNReal.Tendsto.sub hf (tendsto_const_nhds (x := ν {s}))
          (Or.inl (measure_ne_top ν _))
      have h := ENNReal.Tendsto.const_mul (a := D) (tendsto_finsetSum S hterm) (Or.inr hDtop)
      simpa using h
    filter_upwards [hA, hB.eventually_lt_const hδ, eventually_gt_atTop 0] with N hA hB hN0
    have : Nonempty (Fin N) := ⟨⟨0, hN0⟩⟩
    have hsupp : ∀ ρ : Measure E, (∀ᵐ x ∂ρ, x ∈ S) → ρ (↑S)ᶜ = 0 := fun ρ h => mem_ae_iff.1 h
    have hsuppν : ν (↑S)ᶜ = 0 := by
      rw [hν, Measure.map_apply (q m).measurable S.measurableSet.compl]
      convert measure_empty (μ := μ)
      ext x
      simp [hS]
    have hsuppe : empirical (fun k : Fin N => q m (ω k)) (↑S)ᶜ = 0 := by
      rw [empirical_apply (fun k : Fin N => q m (ω k)) S.measurableSet.compl]
      simp [hS]
    have t1 : transportDist (empirical fun k : Fin N => ω k)
        (empirical fun k : Fin N => q m (ω k)) ≤ (m + 1 : ℝ≥0∞)⁻¹ := by
      refine (transportDist_empirical_le _ _).trans ?_
      rwa [Fintype.card_fin]
    have t2 : transportDist (empirical fun k : Fin N => q m (ω k)) ν ≤ δ :=
      (transportDist_le_of_finset hsuppe hsuppν fun s hs t ht =>
        (Finset.single_le_sum (f := fun t => edist s t) (fun _ _ => zero_le) ht).trans
          (Finset.single_le_sum (f := fun s => ∑ t ∈ S, edist s t) (fun _ _ => zero_le)
            hs)).trans hB.le
    have t3 : transportDist ν μ ≤ (m + 1 : ℝ≥0∞)⁻¹ := by
      have h := transportDist_map_le μ (f := q m) (g := id) (q m).measurable measurable_id
      rw [Measure.map_id] at h
      refine h.trans (le_of_eq_of_le (lintegral_congr fun x => edist_comm _ _) (hq m).le)
    calc transportDist (empirical fun k : Fin N => ω k) μ
        ≤ transportDist (empirical fun k : Fin N => ω k)
            (empirical fun k : Fin N => q m (ω k))
          + (transportDist (empirical fun k : Fin N => q m (ω k)) ν + transportDist ν μ) :=
          (transportDist_triangle _ _ _).trans (by gcongr; exact transportDist_triangle _ _ _)
      _ ≤ (m + 1 : ℝ≥0∞)⁻¹ + (δ + (m + 1 : ℝ≥0∞)⁻¹) := by gcongr
      _ = _ := by ring
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have h3 : (0 : ℝ≥0∞) < ε / 3 := ENNReal.div_pos hε.ne' (by simp)
  obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt h3.ne'
  have hm' : (m + 1 : ℝ≥0∞)⁻¹ ≤ ε / 3 :=
    (ENNReal.inv_le_inv.2 le_self_add).trans hm.le
  filter_upwards [key m _ h3] with N hN
  exact (hN.trans (by gcongr)).trans_eq (ENNReal.add_thirds ε)

/-- Every probability measure with finite first moment is the limit, in the transport distance, of
empirical measures. -/
theorem exists_tendsto_transportDist_empirical (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : E => ‖x‖) μ) :
    ∃ z : ℕ → E,
      Tendsto (fun N : ℕ => transportDist (empirical fun k : Fin N => z k) μ) atTop (𝓝 0) :=
  (ae_tendsto_transportDist_empirical μ hμ).exists

end SampleTheorem

end PhysicsMath.Mathematics
