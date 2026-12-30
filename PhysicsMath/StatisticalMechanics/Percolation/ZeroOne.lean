module

public import PhysicsMath.StatisticalMechanics.Percolation.Correlations

/-!
# The zero-one law of percolation

Changing finitely many bonds does not change whether there is an infinite open cluster somewhere,
so by the zero-one law such a cluster exists with probability `0` or `1`. It is `1` exactly if
`θ(p) > 0`, and on a connected graph whether that is so does not depend on the site.

## Physical assumptions
- Bond percolation (`Percolation/Basic.lean`) on a connected graph with countably many sites.

## Main results
- `real_existsInfiniteCluster_eq_zero_or_one`
- `real_existsInfiniteCluster_eq_one_iff`: probability `1` iff `θ(p) > 0`
- `theta_pos_iff_theta_pos`, `criticalProbability_eq_criticalProbability`: the site is irrelevant

## References
- S. R. Broadbent, J. M. Hammersley, Proc. Camb. Philos. Soc. **53**, 629 (1957)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SimpleGraph Set unitInterval PhysicsMath.Mathematics

namespace PhysicsMath.StatisticalMechanics.Percolation

variable {V : Type*} {G : SimpleGraph V} {p : I} {x y : V}

/-- The event that some cluster is infinite. -/
def existsInfiniteCluster (G : SimpleGraph V) : Set (Set (Sym2 V)) :=
  ⋃ x, percolationEvent G x

theorem measurableSet_existsInfiniteCluster [Countable V] (G : SimpleGraph V) :
    MeasurableSet (existsInfiniteCluster G) :=
  MeasurableSet.iUnion fun x => measurableSet_percolationEvent G x

/-- Closing finitely many bonds leaves an infinite cluster somewhere. -/
private theorem existsInfiniteCluster_sdiff {ω : Set (Sym2 V)} (F : Finset (Sym2 V))
    (h : ω ∈ existsInfiniteCluster G) : ω \ F ∈ existsInfiniteCluster G := by
  classical
  obtain ⟨x, hx⟩ := mem_iUnion.1 h
  -- Every site of the cluster is reached from `x` or from an end of a closed bond.
  set Z : Set V := insert x (⋃ e ∈ F, {z | z ∈ e}) with hZ
  have hZfin : Z.Finite := by
    refine (F.finite_toSet.biUnion fun e _ => ?_).insert x
    induction e using Sym2.ind with
    | _ a b => exact (Set.toFinite {a, b}).subset fun z hz => by simpa using hz
  have key : ∀ {a b : V}, (openGraph G ω).Walk a b →
      (∃ z ∈ Z, (openGraph G (ω \ F)).Reachable z a) →
      ∃ z ∈ Z, (openGraph G (ω \ F)).Reachable z b := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons a c b hac _ ih =>
      rintro ⟨z, hz, hza⟩
      refine ih ?_
      obtain ⟨hadj, hω⟩ := openGraph_adj.1 hac
      by_cases hF : s(a, c) ∈ F
      · exact ⟨c, mem_insert_of_mem _ (mem_biUnion hF (Sym2.mem_mk_right a c)), .rfl⟩
      · exact ⟨z, hz, hza.trans (Adj.reachable (openGraph_adj.2 ⟨hadj, hω, hF⟩))⟩
  have hsub : cluster G ω x ⊆ ⋃ z ∈ Z, cluster G (ω \ F) z := fun b ⟨q⟩ => by
    obtain ⟨z, hz, hzb⟩ := key q ⟨x, mem_insert _ _, .rfl⟩
    exact mem_biUnion hz hzb
  by_contra hc
  refine hx ((hZfin.biUnion fun z _ => ?_).subset hsub)
  exact Set.not_infinite.1 fun hz => hc (mem_iUnion.2 ⟨z, hz⟩)

/-- **The zero-one law**: an infinite cluster exists with probability `0` or `1`. -/
theorem real_existsInfiniteCluster_eq_zero_or_one [Countable V] (G : SimpleGraph V) (p : I) :
    (bondMeasure G p).real (existsInfiniteCluster G) = 0 ∨
      (bondMeasure G p).real (existsInfiniteCluster G) = 1 := by
  refine setBernoulli_real_eq_zero_or_one (measurableSet_existsInfiniteCluster G) fun F => ?_
  have hup : IsUpperSet (existsInfiniteCluster G) :=
    isUpperSet_iUnion fun x => isUpperSet_percolationEvent G x
  have key : ∀ s t : Set (Sym2 V), s ∩ (F : Set (Sym2 V))ᶜ = t ∩ (F : Set (Sym2 V))ᶜ →
      s ∈ existsInfiniteCluster G → t ∈ existsInfiniteCluster G := fun s t h hs => by
    refine hup ?_ (existsInfiniteCluster_sdiff F hs)
    rw [Set.sdiff_eq, h]
    exact inter_subset_left
  exact fun s t h => ⟨key s t h, key t s h.symm⟩

/-- If `x` percolates with positive probability, so does every site connected to `x`. -/
theorem theta_pos_of_reachable [Countable V] (h : G.Reachable y x) (hx : 0 < theta G p x) :
    0 < theta G p y := by
  classical
  have hp : 0 < (p : ℝ) := by
    refine p.2.1.lt_of_ne' fun h0 => ?_
    have : p = 0 := Subtype.ext h0
    rw [this, theta_zero] at hx
    exact lt_irrefl _ hx
  obtain ⟨w⟩ := h
  have hconn : 0 < (bondMeasure G p).real (connEvent G y x) := by
    have hw : (w.edges.toFinset : Set (Sym2 V)) ⊆ G.edgeSet := fun e he =>
      w.edges_subset_edgeSet (by simpa using he)
    have h1 := setBernoulli_real_forall_mem hw p
    refine (pow_pos hp w.edges.toFinset.card).trans_le (h1.symm.le.trans ?_)
    refine measureReal_mono fun ω hω => ?_
    exact reachable_openGraph_iff.2 ⟨w, fun e he => hω e (List.mem_toFinset.2 he)⟩
  refine (mul_pos hconn hx).trans_le ((harris (measurableSet_connEvent G y x)
    (measurableSet_percolationEvent G x) (isUpperSet_connEvent G y x)
    (isUpperSet_percolationEvent G x)).trans (measureReal_mono ?_))
  rintro ω ⟨hyx, hinf⟩
  refine Set.Infinite.mono (fun z hz => ?_) hinf
  exact Reachable.trans hyx hz

/-- **On a connected graph every site percolates if one does.** -/
theorem theta_pos_iff_theta_pos [Countable V] (hG : G.Preconnected) (x y : V) :
    0 < theta G p x ↔ 0 < theta G p y :=
  ⟨theta_pos_of_reachable (hG y x), theta_pos_of_reachable (hG x y)⟩

/-- On a connected graph the critical probability does not depend on the site. -/
theorem criticalProbability_eq_criticalProbability [Countable V] (hG : G.Preconnected)
    (x y : V) : criticalProbability G x = criticalProbability G y := by
  have : ∀ p : I, theta G p x = 0 ↔ theta G p y = 0 := fun p => by
    rw [← (theta_nonneg G p x).ge_iff_eq', ← (theta_nonneg G p y).ge_iff_eq', ← not_lt, ← not_lt,
      theta_pos_iff_theta_pos hG x y]
  simp only [criticalProbability, this]

/-- **An infinite cluster exists with probability `1` iff `θ(p) > 0`**, and with probability `0`
otherwise. -/
theorem real_existsInfiniteCluster_eq_one_iff [Countable V] (hG : G.Preconnected) (x : V) :
    (bondMeasure G p).real (existsInfiniteCluster G) = 1 ↔ 0 < theta G p x := by
  constructor
  · intro h
    by_contra hx
    have h0 : ∀ y, bondMeasure G p (percolationEvent G y) = 0 := fun y => by
      refine (measureReal_eq_zero_iff).1 (le_antisymm (not_lt.1 fun hy => hx ?_)
        measureReal_nonneg)
      exact (theta_pos_iff_theta_pos hG y x).1 hy
    rw [measureReal_def, existsInfiniteCluster, measure_iUnion_null h0] at h
    exact zero_ne_one h
  · intro h
    refine (real_existsInfiniteCluster_eq_zero_or_one G p).resolve_left fun h0 => ?_
    exact h.not_ge (h0 ▸ measureReal_mono (subset_iUnion (percolationEvent G) x))

end PhysicsMath.StatisticalMechanics.Percolation
