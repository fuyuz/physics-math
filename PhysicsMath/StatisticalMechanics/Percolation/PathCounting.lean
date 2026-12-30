module

public import PhysicsMath.StatisticalMechanics.Percolation.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# No percolation below `1/(Δ - 1)`

An infinite cluster contains open self-avoiding paths of every length. If every site has at most
`Δ` neighbours, there are at most `Δ (Δ - 1)^(n-1)` self-avoiding paths of length `n` from a
site, and each is open with probability `p^n`. So there is no percolation for `p (Δ - 1) < 1`.

## Physical assumptions
- Bond percolation (`Percolation/Basic.lean`) on a graph of bounded degree.

## Main results
- `card_pathLists_le`: there are at most `Δ (Δ - 1)^(n-1)` self-avoiding paths
- `theta_eq_zero_of_mul_lt_one`, `inv_le_criticalProbability`: `p_c ≥ 1/(Δ - 1)`

Not covered: the sharper bound by the connective constant of the graph.

## References
- S. R. Broadbent, J. M. Hammersley, *Percolation processes. I. Crystals and mazes*,
  Proc. Camb. Philos. Soc. **53**, 629 (1957)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SimpleGraph Finset Filter Topology unitInterval
open PhysicsMath.Mathematics

namespace PhysicsMath.StatisticalMechanics.Percolation

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite] {p : I} {x y : V}

/-- The vertex lists of the self-avoiding paths with `n` steps that end at `x`; the new end is
added in front. -/
def pathLists (x : V) : ℕ → Finset (List V)
  | 0 => {[x]}
  | n + 1 => (pathLists x n).biUnion fun l =>
      match l with
      | [] => ∅
      | a :: t => ((G.neighborFinset a).filter (· ∉ a :: t)).image (· :: a :: t)

variable {G}

/-- Every self-avoiding walk that ends at `x` is listed. -/
theorem support_mem_pathLists (q : G.Walk y x) (hq : q.IsPath) :
    q.support ∈ pathLists G x q.length := by
  induction q with
  | nil => exact mem_singleton_self _
  | @cons y z x h q ih =>
    rw [Walk.cons_isPath_iff] at hq
    refine mem_biUnion.2 ⟨q.support, ih hq.1, ?_⟩
    have hs : q.support = z :: q.support.tail := q.cons_tail_support.symm
    rw [Walk.support_cons]
    have hy := hq.2
    rw [hs] at hy ⊢
    exact mem_image.2 ⟨y, mem_filter.2 ⟨(G.mem_neighborFinset _ _).2 h.symm, hy⟩, rfl⟩

private theorem exists_of_mem_pathLists_succ {n : ℕ} {l : List V}
    (hl : l ∈ pathLists G x (n + 1)) :
    ∃ a b t, l = a :: b :: t ∧ G.Adj b a ∧ b :: t ∈ pathLists G x n := by
  obtain ⟨m, hm, hl⟩ := mem_biUnion.1 hl
  cases m with
  | nil => exact absurd hl (notMem_empty _)
  | cons b t =>
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hl
    exact ⟨a, b, t, rfl, (G.mem_neighborFinset _ _).1 (mem_filter.1 ha).1, hm⟩

/-- **There are at most `Δ (Δ - 1)^n` self-avoiding paths with `n + 1` steps.** -/
theorem card_pathLists_le {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) (x : V) (n : ℕ) :
    (pathLists G x (n + 1)).card ≤ Δ * (Δ - 1) ^ n := by
  induction n with
  | zero =>
    have : pathLists G x 1
        = ((G.neighborFinset x).filter (· ∉ [x])).image (· :: [x]) := by
      simp [pathLists]
    rw [this, pow_zero, mul_one]
    exact card_image_le.trans ((card_filter_le _ _).trans
      ((G.card_neighborFinset_eq_degree x).trans_le (hΔ x)))
  | succ n ih =>
    rw [pow_succ, ← mul_assoc]
    refine le_trans ?_ (Nat.mul_le_mul_right _ ih)
    rw [pathLists]
    refine card_biUnion_le_card_mul _ _ _ fun l hl => ?_
    obtain ⟨a, b, t, rfl, hab, -⟩ := exists_of_mem_pathLists_succ hl
    refine card_image_le.trans ?_
    have hsub : (G.neighborFinset a).filter (· ∉ a :: b :: t) ⊆ (G.neighborFinset a).erase b := by
      intro v hv
      rw [mem_filter] at hv
      refine mem_erase.2 ⟨fun h => hv.2 ?_, hv.1⟩
      simp [h]
    refine (card_le_card hsub).trans ?_
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).2 hab.symm),
      G.card_neighborFinset_eq_degree]
    exact Nat.sub_le_sub_right (hΔ a) 1

/-- The bonds between consecutive sites of a list. -/
def listBonds (l : List V) : Finset (Sym2 V) := (List.zipWith (s(·, ·)) l l.tail).toFinset

open scoped Classical in
/-- An infinite cluster contains an open self-avoiding path of every length. -/
theorem percolationEvent_subset_iUnion (x : V) (n : ℕ) :
    percolationEvent G x ⊆ ⋃ l ∈ (pathLists G x n).filter
        (fun l => (listBonds l : Set (Sym2 V)) ⊆ G.edgeSet ∧ (listBonds l).card = n),
      {ω | ∀ e ∈ listBonds l, e ∈ ω} := by
  intro ω hω
  -- Only finitely many sites are reached by paths of fewer than `n` steps.
  obtain ⟨y, hy, hfar⟩ := Set.Infinite.exists_notMem_finset hω
    ((range n).biUnion fun m => (pathLists G x m).biUnion fun l => l.head?.toFinset)
  obtain ⟨q, hq⟩ := (show (openGraph G ω).Reachable y x from
    Reachable.symm hy).exists_isPath
  have hlen : n ≤ q.length := by
    by_contra h
    refine hfar (mem_biUnion.2 ⟨q.length, mem_range.2 (by omega), 
      mem_biUnion.2 ⟨q.support, ?_, ?_⟩⟩)
    · have := support_mem_pathLists (q.mapLe (openGraph_le G ω))
        ((q.isPath_mapLe (openGraph_le G ω)).2 hq)
      rwa [Walk.support_mapLe_eq_support, show (q.mapLe (openGraph_le G ω)).length = q.length from
        Walk.length_map _ _] at this
    · cases q <;> simp
  set r := q.drop (q.length - n) with hr
  have hrp : r.IsPath := hq.drop _
  have hrlen : r.length = n := by rw [hr, Walk.drop_length]; omega
  set r' := r.mapLe (openGraph_le G ω) with hr'
  have hr'p : r'.IsPath := (r.isPath_mapLe (openGraph_le G ω)).2 hrp
  have hr'len : r'.length = n := (Walk.length_map _ _).trans hrlen
  have hbonds : listBonds r'.support = r'.edges.toFinset := by
    rw [listBonds, r'.edges_eq_zipWith_support]
  refine Set.mem_iUnion₂.2 ⟨r'.support, mem_filter.2 ⟨?_, ?_, ?_⟩, fun e he => ?_⟩
  · have := support_mem_pathLists r' hr'p
    rw [hr'len] at this
    exact this
  · rw [hbonds]
    exact fun e he => r'.edges_subset_edgeSet (List.mem_toFinset.1 he)
  · rw [hbonds, List.toFinset_card_of_nodup hr'p.isTrail.edges_nodup, r'.length_edges, hr'len]
  · rw [hbonds, List.mem_toFinset, hr', Walk.edges_mapLe_eq_edges] at he
    induction e using Sym2.ind with
    | _ a b => exact (openGraph_adj.1 (r.adj_of_mem_edges he)).2

/-- `θ(p)` is at most the number of paths with `n` steps times `p^n`. -/
theorem theta_le_card_mul_pow (p : I) (x : V) (n : ℕ) :
    theta G p x ≤ (pathLists G x n).card * (p : ℝ) ^ n := by
  classical
  refine (measureReal_mono (percolationEvent_subset_iUnion x n) (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (sum_le_card_nsmul _ _ ((p : ℝ) ^ n) fun l hl => ?_).trans ?_
  · obtain ⟨-, hsub, hcard⟩ := mem_filter.1 hl
    rw [bondMeasure, setBernoulli_real_forall_mem hsub, hcard]
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _)
      (pow_nonneg p.2.1 n)

/-- **No percolation if `p (Δ - 1) < 1`**, where `Δ` bounds the number of neighbours. -/
theorem theta_eq_zero_of_mul_lt_one {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ)
    (h : (p : ℝ) * (Δ - 1 : ℕ) < 1) (x : V) : theta G p x = 0 := by
  have hbound : ∀ n, theta G p x ≤ Δ * p * ((p : ℝ) * (Δ - 1 : ℕ)) ^ n := fun n => by
    refine (theta_le_card_mul_pow p x (n + 1)).trans ?_
    have := mul_le_mul_of_nonneg_right
      (show ((pathLists G x (n + 1)).card : ℝ) ≤ Δ * ((Δ - 1 : ℕ) : ℝ) ^ n by
        exact_mod_cast card_pathLists_le hΔ x n) (pow_nonneg p.2.1 (n + 1))
    exact this.trans_eq (by rw [mul_pow, pow_succ]; ring)
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (mul_nonneg p.2.1 (Nat.cast_nonneg _)) h).const_mul ((Δ : ℝ) * p)
  rw [mul_zero] at hlim
  exact le_antisymm (ge_of_tendsto' hlim hbound) (theta_nonneg G p x)

/-- **The critical probability is at least `1/(Δ - 1)`** if every site has at most `Δ ≥ 2`
neighbours. -/
theorem inv_le_criticalProbability [Countable V] {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ)
    (h2 : 2 ≤ Δ) (x : V) : (((Δ - 1 : ℕ) : ℝ))⁻¹ ≤ criticalProbability G x := by
  have h1 : (1 : ℝ) ≤ (Δ - 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ Δ - 1)
  have h0 : (0 : ℝ) < (Δ - 1 : ℕ) := one_pos.trans_le h1
  refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
  rcases lt_or_ge a 0 with ha0 | ha0
  · exact ha0.le.trans (criticalProbability_mem_Icc G x).1
  have ha1 : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0, ha.le.trans (inv_le_one_of_one_le₀ h1)⟩
  refine le_csSup ⟨1, ?_⟩ ⟨⟨a, ha1⟩, theta_eq_zero_of_mul_lt_one hΔ ?_ x, rfl⟩
  · rintro _ ⟨q, -, rfl⟩
    exact q.2.2
  · have := mul_lt_mul_of_pos_right ha h0
    rwa [inv_mul_cancel₀ h0.ne'] at this

end PhysicsMath.StatisticalMechanics.Percolation
