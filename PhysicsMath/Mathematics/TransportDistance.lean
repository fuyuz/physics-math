module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# The transport distance between measures

The distance of Kantorovich and Rubinstein, also called Wasserstein distance `W₁`: the infimum of
the mean distance `∫ d(x, y) dπ` over the couplings `π` of two measures. It takes values in
`[0, ∞]`. Pure measure theory; no physical assumption is used.

## Main results
- `transportDist_map_le`: two maps of the same measure give a coupling
- `transportDist_triangle`: the triangle inequality, by gluing couplings
- `edist_integral_le_transportDist`: the distance controls integrals of Lipschitz functions
- `tendsto_of_tendsto_transportDist`: convergence in this distance implies weak convergence
- `transportDist_le_of_finset`: measures on a finite set are close if their weights are close

## Not covered
- That the infimum is attained, and the duality formula of Kantorovich and Rubinstein.

## References
- C. Villani, *Topics in Optimal Transportation*, Graduate Studies in Mathematics **58** (2003)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace PhysicsMath.Mathematics

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The **transport distance** `W₁(μ, ν) = inf ∫ d(x, y) dπ`, over the measures `π` on the product
with the marginals `μ` and `ν`. It is `∞` if there is no such `π`. -/
noncomputable def transportDist [PseudoEMetricSpace α] (μ ν : Measure α) : ℝ≥0∞ :=
  ⨅ (π : Measure (α × α)) (_ : π.fst = μ) (_ : π.snd = ν), ∫⁻ p, edist p.1 p.2 ∂π

section Basic

variable [PseudoEMetricSpace α]

/-- The distance is at most the cost of any coupling. -/
theorem transportDist_le_of_coupling {μ ν : Measure α} (π : Measure (α × α)) (h₁ : π.fst = μ)
    (h₂ : π.snd = ν) : transportDist μ ν ≤ ∫⁻ p, edist p.1 p.2 ∂π :=
  iInf_le_of_le π (iInf_le_of_le h₁ (iInf_le _ h₂))

theorem le_transportDist {μ ν : Measure α} {c : ℝ≥0∞}
    (h : ∀ π : Measure (α × α), π.fst = μ → π.snd = ν → c ≤ ∫⁻ p, edist p.1 p.2 ∂π) :
    c ≤ transportDist μ ν :=
  le_iInf fun π => le_iInf fun h₁ => le_iInf fun h₂ => h π h₁ h₂

variable [OpensMeasurableSpace α] [SecondCountableTopology α]

/-- Two maps of the same measure give a coupling of the two image measures. -/
theorem transportDist_map_le (ρ : Measure β) {f g : β → α} (hf : Measurable f)
    (hg : Measurable g) :
    transportDist (ρ.map f) (ρ.map g) ≤ ∫⁻ b, edist (f b) (g b) ∂ρ := by
  refine (transportDist_le_of_coupling (ρ.map fun b => (f b, g b)) ?_ ?_).trans_eq ?_
  · exact Measure.fst_map_prodMk hf hg
  · exact Measure.snd_map_prodMk hf hg
  · exact lintegral_map measurable_edist (hf.prodMk hg)

@[simp]
theorem transportDist_self (μ : Measure α) : transportDist μ μ = 0 := by
  refine le_antisymm ?_ zero_le
  have h := transportDist_map_le μ (f := id) (g := id) measurable_id measurable_id
  simpa using h

theorem transportDist_comm (μ ν : Measure α) : transportDist μ ν = transportDist ν μ := by
  suffices h : ∀ μ ν : Measure α, transportDist μ ν ≤ transportDist ν μ from
    le_antisymm (h μ ν) (h ν μ)
  intro μ ν
  refine le_transportDist fun π h₁ h₂ => ?_
  refine (transportDist_le_of_coupling (π.map Prod.swap) ?_ ?_).trans_eq ?_
  · rw [Measure.fst_map_swap, h₂]
  · rw [Measure.snd_map_swap, h₁]
  · rw [lintegral_map measurable_edist measurable_swap]
    exact lintegral_congr fun p => edist_comm _ _

end Basic

/-- **The triangle inequality**: two couplings with a common marginal are glued together. -/
theorem transportDist_triangle [PseudoEMetricSpace α] [OpensMeasurableSpace α]
    [SecondCountableTopology α] [StandardBorelSpace α] (μ ν ρ : Measure α)
    [IsFiniteMeasure ν] :
    transportDist μ ρ ≤ transportDist μ ν + transportDist ν ρ := by
  cases isEmpty_or_nonempty α
  · rw [Subsingleton.elim ρ ν]
    exact le_self_add
  refine ENNReal.le_of_forall_pos_le_add fun ε _ _ => ?_
  have key : ∀ π₁ : Measure (α × α), π₁.fst = μ → π₁.snd = ν → ∀ π₂ : Measure (α × α),
      π₂.fst = ν → π₂.snd = ρ → transportDist μ ρ
        ≤ (∫⁻ p, edist p.1 p.2 ∂π₁) + ∫⁻ p, edist p.1 p.2 ∂π₂ := by
    intro π₁ h₁ h₁' π₂ h₂ h₂'
    have : IsFiniteMeasure π₁ := ⟨by
      rw [← Measure.snd_univ, h₁']
      exact measure_lt_top _ _⟩
    have : IsFiniteMeasure π₂ := ⟨by
      rw [← Measure.fst_univ, h₂]
      exact measure_lt_top _ _⟩
    set κ : Kernel α α := π₂.condKernel with hκ
    set γ : Measure ((α × α) × α) := π₁ ⊗ₘ (κ.comap Prod.snd measurable_snd) with hγ
    have hγ₁ : γ.map Prod.fst = π₁ := Measure.fst_compProd _ _
    have hm : Measurable fun q : (α × α) × α => (q.1.2, q.2) :=
      (measurable_snd.comp measurable_fst).prodMk measurable_snd
    have hγ₂ : γ.map (fun q => (q.1.2, q.2)) = π₂ := by
      conv_rhs => rw [← π₂.disintegrate π₂.condKernel, h₂, ← hκ]
      refine Measure.ext fun s hs => ?_
      rw [Measure.map_apply hm hs, hγ, Measure.compProd_apply (hm hs),
        Measure.compProd_apply hs, ← h₁', Measure.snd,
        lintegral_map (Kernel.measurable_kernel_prodMk_left hs) measurable_snd]
      rfl
    have hm' : Measurable fun q : (α × α) × α => (q.1.1, q.2) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    refine (transportDist_le_of_coupling (γ.map fun q => (q.1.1, q.2)) ?_ ?_).trans ?_
    · rw [Measure.fst, Measure.map_map measurable_fst hm', ← h₁, Measure.fst, ← hγ₁,
        Measure.map_map measurable_fst measurable_fst]
      rfl
    · rw [Measure.snd, Measure.map_map measurable_snd hm', ← h₂', Measure.snd, ← hγ₂,
        Measure.map_map measurable_snd hm]
      rfl
    · rw [lintegral_map measurable_edist hm']
      conv_rhs => rw [← hγ₁, ← hγ₂, lintegral_map measurable_edist measurable_fst,
        lintegral_map measurable_edist hm]
      refine (lintegral_mono fun q : (α × α) × α => edist_triangle q.1.1 q.1.2 q.2).trans_eq ?_
      exact lintegral_add_left (measurable_edist.comp measurable_fst) _
  have hsub : ∀ μ ν : Measure α, transportDist μ ν
      = ⨅ π : {π : Measure (α × α) // π.fst = μ ∧ π.snd = ν}, ∫⁻ p, edist p.1 p.2 ∂π.1 := by
    intro μ ν
    rw [transportDist, iInf_subtype]
    simp_rw [iInf_and]
  have h : transportDist μ ρ ≤ transportDist μ ν + transportDist ν ρ := by
    rw [hsub μ ν, hsub ν ρ]
    exact ENNReal.le_iInf_add_iInf fun a b => key a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2
  exact h.trans le_self_add

section Integral

variable [PseudoMetricSpace α] [OpensMeasurableSpace α] [SecondCountableTopology α]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The transport distance controls integrals of Lipschitz functions**:
`|∫ f dμ - ∫ f dν| ≤ Lip(f) W₁(μ, ν)`. -/
theorem edist_integral_le_transportDist {μ ν : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : α → F} {C : ℝ≥0} (hf : LipschitzWith C f)
    (hfm : StronglyMeasurable f) (hμ : Integrable f μ) (hν : Integrable f ν) :
    edist (∫ x, f x ∂μ) (∫ x, f x ∂ν) ≤ C * transportDist μ ν := by
  have key : ∀ π : Measure (α × α), π.fst = μ → π.snd = ν →
      edist (∫ x, f x ∂μ) (∫ x, f x ∂ν) ≤ C * ∫⁻ p, edist p.1 p.2 ∂π := by
    intro π h₁ h₂
    subst h₁ h₂
    have hi₁ : Integrable (fun p : α × α => f p.1) π :=
      (integrable_map_measure hfm.aestronglyMeasurable measurable_fst.aemeasurable).1 hμ
    have hi₂ : Integrable (fun p : α × α => f p.2) π :=
      (integrable_map_measure hfm.aestronglyMeasurable measurable_snd.aemeasurable).1 hν
    rw [Measure.fst, Measure.snd,
      integral_map measurable_fst.aemeasurable hfm.aestronglyMeasurable,
      integral_map measurable_snd.aemeasurable hfm.aestronglyMeasurable,
      eDist_eq_eNorm_sub, ← integral_sub hi₁ hi₂,
      ← lintegral_const_mul _ measurable_edist]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun p => ?_)
    rw [← eDist_eq_eNorm_sub]
    exact hf p.1 p.2
  rcases eq_or_ne C 0 with rfl | hC
  · have h := key (μ.prod ν) (by simp) (by simp)
    simp only [ENNReal.coe_zero, zero_mul] at h ⊢
    exact h
  · rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl (by simpa using hC))
      (Or.inl ENNReal.coe_ne_top)]
    refine le_transportDist fun π h₁ h₂ => ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl (by simpa using hC)) (Or.inl ENNReal.coe_ne_top),
      mul_comm]
    exact key π h₁ h₂

/-- Convergence in the transport distance implies **weak convergence** of probability
measures. -/
theorem tendsto_of_tendsto_transportDist {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated]
    {μs : ι → ProbabilityMeasure α} {μ : ProbabilityMeasure α}
    (h : Tendsto (fun i => transportDist (μs i : Measure α) (μ : Measure α)) l (𝓝 0)) :
    Tendsto μs l (𝓝 μ) := by
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  intro f ⟨B, hB⟩ ⟨C, hC⟩
  have hint : ∀ ρ : ProbabilityMeasure α, Integrable f (ρ : Measure α) := by
    intro ρ
    obtain ⟨x₀⟩ := (nonempty_of_isProbabilityMeasure (ρ : Measure α))
    refine Integrable.of_bound hC.continuous.aestronglyMeasurable (‖f x₀‖ + B)
      (ae_of_all _ fun x => ?_)
    have h1 := hB x x₀
    rw [dist_eq_norm] at h1
    linarith [norm_le_norm_add_norm_sub' (f x) (f x₀)]
  rw [tendsto_iff_edist_tendsto_0]
  have h0 : Tendsto (fun i => (C : ℝ≥0∞) * transportDist (μs i : Measure α) (μ : Measure α)) l
      (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h (Or.inr ENNReal.coe_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
    fun i => edist_integral_le_transportDist hC hC.continuous.stronglyMeasurable (hint _) (hint _)

end Integral

/-- A measure that vanishes outside a finite set is the sum of its point masses. -/
theorem eq_sum_smul_dirac_of_compl_null [MeasurableSingletonClass α] {μ : Measure α}
    {S : Finset α} (h : μ (↑S)ᶜ = 0) : μ = ∑ s ∈ S, μ {s} • Measure.dirac s := by
  conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem (s := (↑S : Set α)) (μ := μ)
    (show (↑S : Set α) ∈ ae μ from mem_ae_iff.2 h)]
  rw [← Set.biUnion_of_singleton (↑S : Set α)]
  simp only [Finset.mem_coe]
  rw [Measure.restrict_biUnion_finset (fun _ _ _ _ hab => by simpa using hab)
    (fun _ => measurableSet_singleton _), Measure.sum_fintype]
  simp only [Measure.restrict_singleton]
  exact Finset.sum_coe_sort S fun s => μ {s} • Measure.dirac s

/-- **Measures on a finite set**: the transport distance is at most the diameter of the set times
the excess of the weights. -/
theorem transportDist_le_of_finset [PseudoEMetricSpace α] [OpensMeasurableSpace α]
    [SecondCountableTopology α] [MeasurableSingletonClass α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {S : Finset α} (hμ : μ (↑S)ᶜ = 0)
    (hν : ν (↑S)ᶜ = 0) {D : ℝ≥0∞} (hD : ∀ s ∈ S, ∀ t ∈ S, edist s t ≤ D) :
    transportDist μ ν ≤ D * ∑ s ∈ S, (μ {s} - ν {s}) := by
  set c : α → ℝ≥0∞ := fun s => min (μ {s}) (ν {s}) with hc
  set a : Measure α := ∑ s ∈ S, (μ {s} - c s) • Measure.dirac s with ha
  set b : Measure α := ∑ s ∈ S, (ν {s} - c s) • Measure.dirac s with hb
  set d : Measure α := ∑ s ∈ S, c s • Measure.dirac s with hd
  have hsum : ∀ ρ : Measure α, ρ (↑S)ᶜ = 0 → (∀ s, c s ≤ ρ {s}) →
      ρ = d + ∑ s ∈ S, (ρ {s} - c s) • Measure.dirac s := by
    intro ρ hρ hle
    conv_lhs => rw [eq_sum_smul_dirac_of_compl_null hρ]
    rw [hd, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by rw [← add_smul, add_tsub_cancel_of_le (hle s)]
  have hμ' : μ = d + a := hsum μ hμ fun _ => min_le_left _ _
  have hν' : ν = d + b := hsum ν hν fun _ => min_le_right _ _
  have hmass : ∀ f : α → ℝ≥0∞, (∑ s ∈ S, f s • Measure.dirac s) Set.univ = ∑ s ∈ S, f s := by
    intro f
    simp [sum_apply]
  have hdtop : d Set.univ ≠ ∞ := by
    refine ne_top_of_le_ne_top (measure_ne_top μ Set.univ) ?_
    conv_rhs => rw [hμ']
    exact le_self_add
  have hab : a Set.univ = b Set.univ := by
    have h1 : d Set.univ + a Set.univ = 1 := by
      rw [← add_apply, ← hμ', measure_univ]
    have h2 : d Set.univ + b Set.univ = 1 := by
      rw [← add_apply, ← hν', measure_univ]
    exact (ENNReal.add_right_inj hdtop).1 (h1.trans h2.symm)
  have hamass : a Set.univ = ∑ s ∈ S, (μ {s} - ν {s}) := by
    rw [ha, hmass]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [hc]
    rcases le_total (μ {s}) (ν {s}) with h | h
    · rw [min_eq_left h, tsub_self, tsub_eq_zero_of_le h]
    · rw [min_eq_right h]
  have hatop : a Set.univ ≠ ∞ := by
    refine ne_top_of_le_ne_top (measure_ne_top μ Set.univ) ?_
    conv_rhs => rw [hμ']
    exact le_add_self
  have : IsFiniteMeasure a := ⟨hatop.lt_top⟩
  have : IsFiniteMeasure b := ⟨hab ▸ hatop.lt_top⟩
  set r := a Set.univ with hr
  set π : Measure (α × α) := d.map (fun x => (x, x)) + r⁻¹ • a.prod b with hπ
  have hdiag : Measurable fun x : α => (x, x) := measurable_id.prodMk measurable_id
  have hnorm : ∀ ρ : Measure α, ρ Set.univ = r → r⁻¹ • r • ρ = ρ := by
    intro ρ hρ
    rcases eq_or_ne r 0 with h0 | h0
    · have : ρ = 0 := Measure.measure_univ_eq_zero.1 (hρ.trans h0)
      simp [this]
    · rw [smul_smul, ENNReal.inv_mul_cancel h0 hatop, one_smul]
  have h₁ : π.fst = μ := by
    rw [hπ, Measure.fst_add, Measure.fst, Measure.map_map measurable_fst hdiag]
    have : (r⁻¹ • a.prod b).fst = r⁻¹ • (b Set.univ) • a := by
      rw [Measure.fst, Measure.map_smul, Measure.map_fst_prod]
      exact measurable_fst.aemeasurable
    rw [this, ← hab, hnorm a rfl]
    exact (congrArg (· + a) Measure.map_id).trans hμ'.symm
  have h₂ : π.snd = ν := by
    rw [hπ, Measure.snd_add, Measure.snd, Measure.map_map measurable_snd hdiag]
    have : (r⁻¹ • a.prod b).snd = r⁻¹ • r • b := by
      rw [Measure.snd, Measure.map_smul, Measure.map_snd_prod]
      exact measurable_snd.aemeasurable
    rw [this, hnorm b hab.symm]
    exact (congrArg (· + b) Measure.map_id).trans hν'.symm
  refine (transportDist_le_of_coupling π h₁ h₂).trans ?_
  rw [hπ, lintegral_add_measure, lintegral_map measurable_edist hdiag, lintegral_smul_measure]
  simp only [edist_self, lintegral_zero, zero_add, smul_eq_mul]
  have hS : ∀ᵐ p ∂a.prod b, edist p.1 p.2 ≤ D := by
    have haS : ∀ᵐ x ∂a, x ∈ S := by
      refine mem_ae_iff.2 ?_
      refine le_antisymm (le_of_le_of_eq ?_ hμ) zero_le
      conv_rhs => rw [hμ']
      exact le_add_self
    have hbS : ∀ᵐ x ∂b, x ∈ S := by
      refine mem_ae_iff.2 ?_
      refine le_antisymm (le_of_le_of_eq ?_ hν) zero_le
      conv_rhs => rw [hν']
      exact le_add_self
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae haS,
      Measure.quasiMeasurePreserving_snd.ae hbS] with p hp hq
    exact hD _ hp _ hq
  refine (mul_le_mul_right (lintegral_mono_ae hS) _).trans ?_
  rw [lintegral_const, ← Set.univ_prod_univ, Measure.prod_prod, ← hab, ← hamass]
  rcases eq_or_ne r 0 with h0 | h0
  · simp [h0]
  · rw [mul_left_comm, ← mul_assoc r⁻¹, ENNReal.inv_mul_cancel h0 hatop, one_mul]

end PhysicsMath.Mathematics
