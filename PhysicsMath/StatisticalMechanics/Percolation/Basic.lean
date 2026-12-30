module

public import PhysicsMath.Mathematics.BernoulliSets
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Bond percolation

Every bond of a graph is open with probability `p`, independently of the others. The cluster of a
site is the set of sites it reaches through open bonds; `θ(p)` is the probability that it is
infinite, and `p_c` is the largest `p` below which `θ` vanishes.

## Physical assumptions
- The bonds of the graph are open independently, each with the same probability `p`. The graph and
  `p` are inputs that describe the system.

## Main definitions
- `bondMeasure`, `openGraph`, `cluster`
- `theta`: the probability of percolation from a site
- `criticalProbability`: `p_c = sup {p | θ(p) = 0}`
- `meanClusterSize`: the expected number of sites of the cluster

## Main results
- `measurableSet_percolationEvent`
- `monotone_theta`: `θ` increases with `p`
- `theta_eq_zero_of_lt_criticalProbability`, `theta_pos_of_criticalProbability_lt`
- `theta_le_of_hom`: more bonds, more percolation
- `lintegral_encard_cluster`

Not covered: site percolation, long-range bonds, continuity of `θ`, uniqueness of the infinite
cluster.

## References
- S. R. Broadbent, J. M. Hammersley, *Percolation processes. I. Crystals and mazes*,
  Proc. Camb. Philos. Soc. **53**, 629 (1957)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SimpleGraph Set unitInterval PhysicsMath.Mathematics
open scoped ENNReal

namespace PhysicsMath.StatisticalMechanics.Percolation

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {ω ω' : Set (Sym2 V)}
  {p q : I} {x y : V}

/-- The **open graph**: the bonds of `G` that are open in the configuration `ω`. -/
def openGraph (G : SimpleGraph V) (ω : Set (Sym2 V)) : SimpleGraph V := G ⊓ fromEdgeSet ω

/-- The law of the configuration: each bond of `G` is open with probability `p`, independently of
the others. -/
noncomputable def bondMeasure (G : SimpleGraph V) (p : I) : Measure (Set (Sym2 V)) :=
  setBer(G.edgeSet, p)

instance (G : SimpleGraph V) (p : I) : IsProbabilityMeasure (bondMeasure G p) := by
  unfold bondMeasure; infer_instance

/-- The event that `x` is connected to `y` by open bonds. -/
def connEvent (G : SimpleGraph V) (x y : V) : Set (Set (Sym2 V)) :=
  {ω | (openGraph G ω).Reachable x y}

/-- The **cluster** of `x`: the sites it reaches through open bonds. -/
def cluster (G : SimpleGraph V) (ω : Set (Sym2 V)) (x : V) : Set V :=
  {y | (openGraph G ω).Reachable x y}

/-- The event that the cluster of `x` is infinite. -/
def percolationEvent (G : SimpleGraph V) (x : V) : Set (Set (Sym2 V)) :=
  {ω | (cluster G ω x).Infinite}

/-- The **percolation probability** `θ(p)`: the probability that the cluster of `x` is
infinite. -/
noncomputable def theta (G : SimpleGraph V) (p : I) (x : V) : ℝ :=
  (bondMeasure G p).real (percolationEvent G x)

/-- The **critical probability** `p_c = sup {p | θ(p) = 0}`. -/
noncomputable def criticalProbability (G : SimpleGraph V) (x : V) : ℝ :=
  sSup ((↑) '' {p : I | theta G p x = 0})

/-- The **mean cluster size**, the sum of the probabilities that `x` is connected to `y`. -/
noncomputable def meanClusterSize (G : SimpleGraph V) (p : I) (x : V) : ℝ≥0∞ :=
  ∑' y, bondMeasure G p (connEvent G x y)

@[simp]
theorem openGraph_adj : (openGraph G ω).Adj x y ↔ G.Adj x y ∧ s(x, y) ∈ ω := by
  simp only [openGraph, inf_adj, fromEdgeSet_adj]
  exact and_congr_right fun h => and_iff_left h.ne

theorem openGraph_le (G : SimpleGraph V) (ω : Set (Sym2 V)) : openGraph G ω ≤ G := inf_le_left

theorem openGraph_mono (h : ω ⊆ ω') : openGraph G ω ≤ openGraph G ω' :=
  inf_le_inf_left G (fromEdgeSet_mono h)

theorem isUpperSet_connEvent (G : SimpleGraph V) (x y : V) : IsUpperSet (connEvent G x y) :=
  fun _ _ h hr => Reachable.mono (openGraph_mono h) hr

theorem isUpperSet_percolationEvent (G : SimpleGraph V) (x : V) :
    IsUpperSet (percolationEvent G x) := fun _ _ h hr =>
  Set.Infinite.mono (fun _ hy => Reachable.mono (openGraph_mono h) hy) hr

/-- Two sites are connected iff some walk of the graph between them uses open bonds only. -/
theorem reachable_openGraph_iff :
    (openGraph G ω).Reachable x y ↔ ∃ w : G.Walk x y, ∀ e ∈ w.edges, e ∈ ω := by
  constructor
  · rintro ⟨w⟩
    refine ⟨w.mapLe (openGraph_le G ω), fun e he => ?_⟩
    rw [Walk.edges_mapLe_eq_edges] at he
    induction e using Sym2.ind with
    | _ a b => exact (openGraph_adj.1 (w.adj_of_mem_edges he)).2
  · rintro ⟨w, hw⟩
    refine ⟨w.transfer _ fun e he => ?_⟩
    induction e using Sym2.ind with
    | _ a b => exact openGraph_adj.2 ⟨w.adj_of_mem_edges he, hw _ he⟩

theorem measurableSet_connEvent [Countable V] (G : SimpleGraph V) (x y : V) :
    MeasurableSet (connEvent G x y) := by
  have : Countable (G.Walk x y) :=
    Function.Injective.countable (f := Walk.support) fun _ _ h => Walk.ext_support h
  have : connEvent G x y = ⋃ w : G.Walk x y, {ω | ∀ e ∈ {e | e ∈ w.edges}, e ∈ ω} := by
    ext ω
    simp only [connEvent, mem_ofPred_eq, mem_iUnion]
    exact reachable_openGraph_iff
  rw [this]
  exact MeasurableSet.iUnion fun w =>
    measurableSet_setOf_forall_mem _ w.edges.finite_toSet.countable

theorem percolationEvent_eq_iInter (G : SimpleGraph V) (x : V) :
    percolationEvent G x = ⋂ F : Finset V, ⋃ y ∈ {y : V | y ∉ F}, connEvent G x y := by
  ext ω
  simp only [percolationEvent, mem_ofPred_eq, mem_iInter, mem_iUnion, exists_prop]
  constructor
  · intro h F
    obtain ⟨y, hy, hF⟩ := h.exists_notMem_finset F
    exact ⟨y, hF, hy⟩
  · intro h hfin
    obtain ⟨y, hF, hy⟩ := h hfin.toFinset
    exact hF (hfin.mem_toFinset.2 hy)

/-- **Percolation is an event.** -/
theorem measurableSet_percolationEvent [Countable V] (G : SimpleGraph V) (x : V) :
    MeasurableSet (percolationEvent G x) := by
  rw [percolationEvent_eq_iInter]
  exact MeasurableSet.iInter fun F => MeasurableSet.biUnion (Set.to_countable _)
    fun y _ => measurableSet_connEvent G x y

theorem theta_nonneg (G : SimpleGraph V) (p : I) (x : V) : 0 ≤ theta G p x := measureReal_nonneg

theorem theta_le_one (G : SimpleGraph V) (p : I) (x : V) : theta G p x ≤ 1 := measureReal_le_one

/-- **`θ` increases with `p`.** -/
theorem monotone_theta [Countable V] (G : SimpleGraph V) (x : V) :
    Monotone fun p => theta G p x := fun _ _ h =>
  setBernoulli_mono (measurableSet_percolationEvent G x) (isUpperSet_percolationEvent G x)
    subset_rfl h

/-- Without open bonds there is no percolation. -/
@[simp]
theorem theta_zero [Countable V] (G : SimpleGraph V) (x : V) : theta G 0 x = 0 := by
  have h : (∅ : Set (Sym2 V)) ∉ percolationEvent G x := fun h => by
    refine h ((finite_singleton x).subset fun y hy => ?_)
    have hbot : openGraph G ∅ = ⊥ := by rw [openGraph, fromEdgeSet_empty, inf_bot_eq]
    rw [cluster, hbot] at hy
    exact (reachable_bot.1 hy).symm
  rw [theta, bondMeasure, setBernoulli_zero, measureReal_def,
    Measure.dirac_apply' _ (measurableSet_percolationEvent G x), indicator_of_notMem h,
    ENNReal.toReal_zero]

private theorem bddAbove_theta_eq_zero (G : SimpleGraph V) (x : V) :
    BddAbove ((↑) '' {p : I | theta G p x = 0} : Set ℝ) :=
  ⟨1, by rintro _ ⟨p, _, rfl⟩; exact p.2.2⟩

private theorem nonempty_theta_eq_zero [Countable V] (G : SimpleGraph V) (x : V) :
    ((↑) '' {p : I | theta G p x = 0} : Set ℝ).Nonempty :=
  ⟨_, 0, theta_zero G x, rfl⟩

theorem criticalProbability_mem_Icc [Countable V] (G : SimpleGraph V) (x : V) :
    criticalProbability G x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨le_csSup (bddAbove_theta_eq_zero G x) ⟨0, theta_zero G x, rfl⟩, ?_⟩
  exact csSup_le (nonempty_theta_eq_zero G x) (by rintro _ ⟨p, _, rfl⟩; exact p.2.2)

/-- No percolation below the critical probability. -/
theorem theta_eq_zero_of_lt_criticalProbability [Countable V]
    (h : (p : ℝ) < criticalProbability G x) : theta G p x = 0 := by
  obtain ⟨_, ⟨q, hq, rfl⟩, hpq⟩ := exists_lt_of_lt_csSup (nonempty_theta_eq_zero G x) h
  exact le_antisymm ((monotone_theta G x (le_of_lt hpq)).trans_eq hq) (theta_nonneg G p x)

/-- **Percolation above the critical probability.** -/
theorem theta_pos_of_criticalProbability_lt (h : criticalProbability G x < p) :
    0 < theta G p x :=
  (theta_nonneg G p x).lt_of_ne' fun h0 =>
    h.not_ge (le_csSup (bddAbove_theta_eq_zero G x) ⟨p, h0, rfl⟩)

/-- The critical probability is the point where `θ` becomes positive. -/
theorem criticalProbability_eq_of [Countable V] {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (h0 : ∀ p : I, (p : ℝ) < c → theta G p x = 0)
    (h1 : ∀ p : I, c < p → 0 < theta G p x) : criticalProbability G x = c := by
  have hpc := criticalProbability_mem_Icc G x
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun a ha => ?_)
    (le_of_forall_lt_imp_le_of_dense fun a ha => ?_)
  · by_contra h
    push Not at h
    have ha1 : a ∈ Icc (0 : ℝ) 1 := ⟨hc.1.trans ha.le, h.le.trans hpc.2⟩
    exact (h1 ⟨a, ha1⟩ ha).ne' (theta_eq_zero_of_lt_criticalProbability h)
  · rcases lt_or_ge a 0 with ha0 | ha0
    · exact ha0.le.trans hpc.1
    have ha1 : a ∈ Icc (0 : ℝ) 1 := ⟨ha0, ha.le.trans hc.2⟩
    exact le_csSup (bddAbove_theta_eq_zero G x) ⟨⟨a, ha1⟩, h0 _ ha, rfl⟩

/-! ### Embeddings -/

/-- The configuration of `G` seen through an injective graph homomorphism `G →g H` has the law of
percolation on the preimage of the bonds of `H`. -/
theorem bondMeasure_map_preimage {f : V → W} (hf : Function.Injective f) (H : SimpleGraph W)
    (p : I) : (bondMeasure H p).map (fun ω => Sym2.map f ⁻¹' ω) = bondMeasure (H.comap f) p := by
  have h : Sym2.map f ⁻¹' H.edgeSet = (H.comap f).edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ a b => rfl
  rw [bondMeasure, bondMeasure, setBernoulli_map_preimage (Sym2.map.injective hf), h]

theorem measurable_preimage_sym2Map (f : V → W) :
    Measurable fun ω : Set (Sym2 W) => Sym2.map f ⁻¹' ω :=
  measurable_set_iff.2 fun e => measurable_set_mem (Sym2.map f e)

/-- An open connection of the preimage maps to one of `H`. -/
theorem reachable_map {f : V → W} (hf : Function.Injective f) (hadj : ∀ a b, G.Adj a b →
    H.Adj (f a) (f b)) {η : Set (Sym2 W)}
    (h : (openGraph G (Sym2.map f ⁻¹' η)).Reachable x y) :
    (openGraph H η).Reachable (f x) (f y) := by
  have := hf
  refine h.map (⟨f, fun {a b} hab => ?_⟩ : openGraph G (Sym2.map f ⁻¹' η) →g openGraph H η)
  rw [openGraph_adj] at hab ⊢
  exact ⟨hadj a b hab.1, hab.2⟩

/-- An increasing event of `G` is at most as probable as its preimage in a larger graph. -/
theorem bondMeasure_real_le_of_injective {f : V → W} (hf : Function.Injective f)
    (hadj : ∀ a b, G.Adj a b → H.Adj (f a) (f b)) {A : Set (Set (Sym2 V))} (hA : MeasurableSet A)
    (hup : IsUpperSet A) (p : I) :
    (bondMeasure G p).real A ≤ (bondMeasure H p).real ((fun ω => Sym2.map f ⁻¹' ω) ⁻¹' A) := by
  have hle : G ≤ H.comap f := fun a b h => hadj a b h
  have hsub : G.edgeSet ⊆ (H.comap f).edgeSet := edgeSet_mono hle
  refine (setBernoulli_mono hA hup hsub le_rfl).trans_eq ?_
  change (bondMeasure (H.comap f) p).real A = _
  rw [← bondMeasure_map_preimage hf, measureReal_def, measureReal_def,
    Measure.map_apply (measurable_preimage_sym2Map f) hA]

/-- **Percolation on a subgraph implies percolation on the graph**: `θ_G(x) ≤ θ_H(f x)` for an
injective graph homomorphism `f`. -/
theorem theta_le_of_hom [Countable V] [Countable W] (f : G →g H) (hf : Function.Injective f)
    (p : I) (x : V) : theta G p x ≤ theta H p (f x) := by
  refine (bondMeasure_real_le_of_injective hf (fun _ _ => f.map_adj)
    (measurableSet_percolationEvent G x) (isUpperSet_percolationEvent G x) p).trans ?_
  refine measureReal_mono fun η hη => ?_
  refine (Set.Infinite.image hf.injOn hη).mono ?_
  rintro _ ⟨y, hy, rfl⟩
  exact reachable_map hf (fun _ _ => f.map_adj) hy

/-- A larger graph has a smaller critical probability. -/
theorem criticalProbability_le_of_hom [Countable V] [Countable W] (f : G →g H)
    (hf : Function.Injective f) (x : V) :
    criticalProbability H (f x) ≤ criticalProbability G x := by
  refine csSup_le_csSup (bddAbove_theta_eq_zero G x) (nonempty_theta_eq_zero H (f x))
    (image_mono fun p hp => ?_)
  exact le_antisymm ((theta_le_of_hom f hf p x).trans_eq hp) (theta_nonneg G p x)

/-! ### The size of the cluster -/

/-- `meanClusterSize` is the expected number of sites of the cluster. -/
theorem lintegral_encard_cluster [Countable V] (G : SimpleGraph V) (p : I) (x : V) :
    ∫⁻ ω, (cluster G ω x).encard ∂bondMeasure G p = meanClusterSize G p x := by
  have h : ∀ ω, ((cluster G ω x).encard : ℝ≥0∞)
      = ∑' y, (connEvent G x y).indicator (fun _ => (1 : ℝ≥0∞)) ω := fun ω => by
    rw [← ENNReal.tsum_set_one, tsum_subtype (cluster G ω x) fun _ => (1 : ℝ≥0∞)]
    exact tsum_congr fun y => rfl
  simp only [h, meanClusterSize]
  rw [lintegral_tsum fun y => (measurable_const.indicator
    (measurableSet_connEvent G x y)).aemeasurable]
  exact tsum_congr fun y => lintegral_indicator_one (measurableSet_connEvent G x y)

end PhysicsMath.StatisticalMechanics.Percolation
