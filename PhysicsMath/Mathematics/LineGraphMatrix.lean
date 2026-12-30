module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The adjacency matrix of a line graph

With the incidence matrix `B` (vertices times edges) of a graph `G`, the adjacency matrix of the
line graph of `G` is `Bᵀ B - 2`. Hence its eigenvalues are at least `-2`, the eigenspace of `-2`
is the kernel of `B`, of dimension at least `|E| - |V|`, and exactly `|E| - |V| + 1` if `G` is
connected and bipartite. No physical assumption is used.

## Main definitions
- `edgeIncidence G R`: the incidence matrix with the columns indexed by the edges

## Main results
- `adjMatrix_lineGraph`: `A(L(G)) = Bᵀ B - 2`
- `neg_two_le_of_lineGraph_eigenvalue`
- `eigenspace_lineGraph_neg_two`: it is the kernel of `B`
- `card_edgeSet_sub_card_le_finrank_eigenspace`
- `finrank_eigenspace_of_connected_bipartite`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix SimpleGraph
open scoped ComplexOrder

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **incidence matrix** with one row per vertex and one column per edge. -/
def edgeIncidence (R : Type*) [Zero R] [One R] : Matrix V G.edgeSet R :=
  Matrix.of fun v e => if v ∈ (e : Sym2 V) then 1 else 0

omit [Fintype V] [DecidableRel G.Adj] in
theorem edgeIncidence_apply {R : Type*} [Zero R] [One R] (v : V) (e : G.edgeSet) :
    edgeIncidence G R v e = if v ∈ (e : Sym2 V) then 1 else 0 := rfl

omit [DecidableRel G.Adj] in
private theorem card_common (e f : G.edgeSet) [DecidableRel G.lineGraph.Adj] :
    (Finset.univ.filter fun v => v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)).card
      = if e = f then 2 else if G.lineGraph.Adj e f then 1 else 0 := by
  have two : ∀ g : G.edgeSet, (Finset.univ.filter fun v => v ∈ (g : Sym2 V)).card = 2 := by
    intro g
    rw [← Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet g.2)]
    congr 1
    ext v
    simp
  split_ifs with h h'
  · subst h
    simpa only [and_self] using two e
  · obtain ⟨hne, v, hv⟩ := lineGraph_adj_iff_exists.1 h'
    refine Finset.card_eq_one.2 ⟨v, Finset.eq_singleton_iff_unique_mem.2 ⟨by simpa using hv, ?_⟩⟩
    intro w hw
    rw [Finset.mem_filter_univ] at hw
    by_contra hwv
    exact hne (Subtype.ext
      (((Sym2.mem_and_mem_iff hwv).1 ⟨hw.1, hv.1⟩).trans
        ((Sym2.mem_and_mem_iff hwv).1 ⟨hw.2, hv.2⟩).symm))
  · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun v _ hv => h' ?_)
    exact lineGraph_adj_iff_exists.2 ⟨h, v, hv⟩

omit [DecidableRel G.Adj] in
/-- **The adjacency matrix of the line graph** is `Bᵀ B - 2`. -/
theorem adjMatrix_lineGraph (R : Type*) [Ring R] [DecidableRel G.lineGraph.Adj] :
    G.lineGraph.adjMatrix R = (edgeIncidence G R)ᵀ * edgeIncidence G R - 2 := by
  ext e f
  have h : ((edgeIncidence G R)ᵀ * edgeIncidence G R) e f
      = ((Finset.univ.filter fun v => v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)).card : R) := by
    rw [Matrix.mul_apply, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [transpose_apply, edgeIncidence_apply, ite_and, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero]
    split_ifs <;> simp
  rw [Matrix.sub_apply, h, card_common, adjMatrix_apply, Matrix.ofNat_apply]
  by_cases hef : e = f
  · subst hef
    simp
  · simp [hef]

omit [Fintype V] [DecidableRel G.Adj] in
theorem conjTranspose_edgeIncidence :
    (edgeIncidence G ℂ)ᴴ = (edgeIncidence G ℂ)ᵀ := by
  ext e v
  simp [edgeIncidence_apply, apply_ite (star : ℂ → ℂ)]

variable [DecidableRel G.lineGraph.Adj]

omit [DecidableRel G.Adj] in
/-- `A + 2` is positive semidefinite. -/
theorem posSemidef_adjMatrix_lineGraph_add_two :
    (G.lineGraph.adjMatrix ℂ + 2).PosSemidef := by
  rw [adjMatrix_lineGraph, sub_add_cancel, ← conjTranspose_edgeIncidence]
  exact posSemidef_conjTranspose_mul_self _

/-- **The eigenvalues of a line graph are at least `-2`.** -/
theorem neg_two_le_of_lineGraph_eigenvalue {μ : ℝ} {ψ : G.edgeSet → ℂ} (h0 : ψ ≠ 0)
    (h : G.lineGraph.adjMatrix ℂ *ᵥ ψ = (μ : ℂ) • ψ) : -2 ≤ μ := by
  have e : (G.lineGraph.adjMatrix ℂ + 2) *ᵥ ψ = ((μ + 2 : ℝ) : ℂ) • ψ := by
    rw [add_mulVec, h, ofNat_mulVec]
    push_cast
    rw [add_smul]
  have p := (posSemidef_adjMatrix_lineGraph_add_two G).dotProduct_mulVec_nonneg ψ
  rw [e, dotProduct_smul, smul_eq_mul] at p
  have q := Complex.pos_iff.1 (dotProduct_star_self_pos_iff.2 h0)
  have r := (Complex.nonneg_iff.1 p).1
  rw [Complex.re_ofReal_mul] at r
  have := nonneg_of_mul_nonneg_left r q.1
  linarith

/-- The eigenspace of `-2` consists of the states whose sum at every vertex vanishes. -/
theorem eigenspace_lineGraph_neg_two :
    Module.End.eigenspace (G.lineGraph.adjMatrix ℂ).mulVecLin (-2)
      = LinearMap.ker (edgeIncidence G ℂ).mulVecLin := by
  rw [← ker_mulVecLin_conjTranspose_mul_self, conjTranspose_edgeIncidence]
  ext ψ
  rw [Module.End.mem_eigenspace_iff, LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply,
    adjMatrix_lineGraph, sub_mulVec, ofNat_mulVec, sub_eq_iff_eq_add]
  have : (-2 : ℂ) • ψ + (OfNat.ofNat 2 : ℂ) • ψ = 0 := by
    rw [← add_smul, neg_add_cancel, zero_smul]
  rw [this]

/-- **At least `|E| - |V|` states have the eigenvalue `-2`.** -/
theorem card_edgeSet_sub_card_le_finrank_eigenspace :
    Fintype.card G.edgeSet - Fintype.card V
      ≤ Module.finrank ℂ (Module.End.eigenspace (G.lineGraph.adjMatrix ℂ).mulVecLin (-2)) := by
  rw [eigenspace_lineGraph_neg_two]
  have h := LinearMap.finrank_range_add_finrank_ker (edgeIncidence G ℂ).mulVecLin
  rw [Module.finrank_pi] at h
  have : Module.finrank ℂ (LinearMap.range (edgeIncidence G ℂ).mulVecLin) ≤ Fintype.card V :=
    (Submodule.finrank_le _).trans_eq (Module.finrank_pi ℂ)
  omega

omit [DecidableRel G.Adj] [DecidableRel G.lineGraph.Adj] in
private theorem transpose_edgeIncidence_mulVec (x : V → ℂ) {p q : V} (h : G.Adj p q) :
    ((edgeIncidence G ℂ)ᵀ *ᵥ x) ⟨s(p, q), h⟩ = x p + x q := by
  have e : ∀ v, (edgeIncidence G ℂ)ᵀ ⟨s(p, q), h⟩ v * x v
      = (if v = p then x v else 0) + (if v = q then x v else 0) := by
    intro v
    simp only [transpose_apply, edgeIncidence_apply, Sym2.mem_iff]
    by_cases hp : v = p
    · simp [hp, h.ne]
    · simp [hp]
  simp only [mulVec, dotProduct, e, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- **For a connected bipartite graph** exactly `|E| - |V| + 1` states have the eigenvalue
`-2`. -/
theorem finrank_eigenspace_of_connected_bipartite (hc : G.Connected) (hb : G.Colorable 2) :
    Module.finrank ℂ (Module.End.eigenspace (G.lineGraph.adjMatrix ℂ).mulVecLin (-2))
      + Fintype.card V = Fintype.card G.edgeSet + 1 := by
  rw [eigenspace_lineGraph_neg_two]
  obtain ⟨c⟩ := hb
  obtain ⟨o⟩ := hc.nonempty
  set s : V → ℂ := fun v => if c v = c o then 1 else -1 with hs
  have flip : ∀ p q, G.Adj p q → s q = -s p := fun p q h => by
    have hpq : c p ≠ c q := c.valid h
    have two : ∀ a b d : Fin 2, a ≠ b → (b = d ↔ ¬a = d) := by decide
    simp only [hs, two _ _ (c o) hpq]
    split_ifs <;> simp
  -- the functions with `x p + x q = 0` on all edges are the multiples of the sign
  have ker : LinearMap.ker ((edgeIncidence G ℂ)ᵀ).mulVecLin = Submodule.span ℂ {s} := by
    refine le_antisymm (fun x hx => ?_) ?_
    · have edge : ∀ p q, G.Adj p q → x q = -x p := fun p q h => by
        have := congrFun (LinearMap.mem_ker.1 hx) ⟨s(p, q), h⟩
        rw [mulVecLin_apply, transpose_edgeIncidence_mulVec G x h] at this
        exact eq_neg_of_add_eq_zero_right this
      have walk : ∀ v, Relation.ReflTransGen G.Adj o v → x v = x o * s v := by
        intro v hv
        induction hv with
        | refl => simp [hs]
        | tail _ h ih => rw [edge _ _ h, ih, flip _ _ h, mul_neg]
      refine Submodule.mem_span_singleton.2 ⟨x o, funext fun v => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul,
        walk v ((reachable_iff_reflTransGen _ _).1 (hc.preconnected o v))]
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      refine LinearMap.mem_ker.2 (funext fun ⟨e, he⟩ => ?_)
      induction e using Sym2.ind with
      | _ p q =>
        rw [mulVecLin_apply, transpose_edgeIncidence_mulVec G s he, flip p q he,
          add_neg_cancel, Pi.zero_apply]
  have s0 : s ≠ 0 := fun h => by
    have := congrFun h o
    simp [hs] at this
  have h1 := LinearMap.finrank_range_add_finrank_ker (edgeIncidence G ℂ).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker ((edgeIncidence G ℂ)ᵀ).mulVecLin
  rw [ker, finrank_span_singleton s0, Module.finrank_pi] at h2
  rw [Module.finrank_pi] at h1
  have r : Module.finrank ℂ (LinearMap.range ((edgeIncidence G ℂ)ᵀ).mulVecLin)
      = Module.finrank ℂ (LinearMap.range (edgeIncidence G ℂ).mulVecLin) := by
    rw [finrank_range_mulVecLin, finrank_range_mulVecLin, rank_transpose]
  omega

end PhysicsMath.Mathematics
