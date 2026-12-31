module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Trails
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.Order.Units

/-!
# Contours in the square lattice

A set `C` of bonds of `ℤ²` is *even* if every plaquette has an even number of its sides in `C`.
In the dual lattice, whose vertices are the plaquettes and whose edges cross the bonds, this says
that every vertex has even degree. An even finite set is the set of bonds across which some
function `ℤ² → {±1}` changes sign. If this function is `-1` at the origin, then `C` contains a
closed dual path around the origin, and there are at most `n 4ⁿ` such paths of length `n`.

This is the combinatorial part of the Peierls argument. No physical assumption is used.

## Main definitions
- `boundaryBonds S`: the bonds with exactly one end in `S`
- `IsEvenBondSet`: every plaquette has an even number of sides in the set
- `insideSign`: the function that changes sign exactly across the bonds of an even set
- `contours`: the bond sets traced by dual paths of `n` steps that start near the origin

## Main results
- `insideSign_boundaryBonds`: the bonds that leave a set are even, with the sign of the set
- `insideSign_mul_insideSign`: `insideSign C` changes sign exactly across `C`
- `insideSign_eq_one_of_outside`: it is `1` outside a box that contains `C`
- `exists_contour`: an even set around the origin contains a closed dual path around the origin
- `card_contours_le`: there are at most `n 4ⁿ` contours of length `n`

## References
- R. Peierls, *On Ising's model of ferromagnetism*, Proc. Cambridge Philos. Soc. **32**, 477 (1936)
- R. B. Griffiths, *Peierls proof of spontaneous magnetization in a two-dimensional Ising
  ferromagnet*, Phys. Rev. **136**, A437 (1964)
-/

@[expose] public section

open Finset SimpleGraph

namespace PhysicsMath.Mathematics.PlanarContours

/-- A point of the square lattice. -/
abbrev Point := Fin 2 → ℤ

/-- The bond `(x, i)` joins `x` to `x + e_i`. -/
abbrev Edge := Point × Fin 2

/-- The unit vector `e_i`. -/
def e (i : Fin 2) : Point := Pi.single i 1

@[simp] theorem e_zero_zero : e 0 0 = 1 := rfl
@[simp] theorem e_zero_one : e 0 1 = 0 := rfl
@[simp] theorem e_one_zero : e 1 0 = 0 := rfl
@[simp] theorem e_one_one : e 1 1 = 1 := rfl

/-- `-1` on the bonds of `C` and `1` elsewhere. -/
def bondSign (C : Finset Edge) (b : Edge) : ℤˣ := if b ∈ C then -1 else 1

/-- The four sides of the plaquette with lower left corner `p`. -/
def plaquette (p : Point) : Finset Edge := {(p, 0), (p + e 1, 0), (p, 1), (p + e 0, 1)}

/-- Every plaquette has an even number of sides in `C`. -/
def IsEvenBondSet (C : Finset Edge) : Prop := ∀ p, ∏ b ∈ plaquette p, bondSign C b = 1

/-- `(-1)` to the number of bonds of `C` that the ray from `x` in the direction of `e_0`
runs through. -/
def insideSign (C : Finset Edge) (x : Point) : ℤˣ :=
  (-1) ^ (C.filter fun b => b.2 = 0 ∧ b.1 1 = x 1 ∧ x 0 ≤ b.1 0).card

private theorem prod_plaquette {M : Type*} [CommMonoid M] (f : Edge → M) (p : Point) :
    ∏ b ∈ plaquette p, f b = f (p, 0) * f (p + e 1, 0) * f (p, 1) * f (p + e 0, 1) := by
  have h1 : p ≠ p + e 1 := fun h => by simpa using congrFun h 1
  have h0 : p ≠ p + e 0 := fun h => by simpa using congrFun h 0
  rw [plaquette, prod_insert (by simp [h1]), prod_insert (by simp), prod_insert (by simp [h0]),
    prod_singleton, mul_assoc, mul_assoc]

/-- The product of the signs over a set of bonds counts the bonds of `C` in it. -/
private theorem prod_bondSign (C s : Finset Edge) :
    ∏ b ∈ s, bondSign C b = (-1) ^ (s.filter (· ∈ C)).card := by
  simp only [bondSign, prod_ite, prod_const, one_pow, mul_one]

private theorem insideSign_horizontal (C : Finset Edge) (x : Point) :
    insideSign C x = insideSign C (x + e 0) * bondSign C (x, 0) := by
  have h : C.filter (fun b => b.2 = 0 ∧ b.1 1 = x 1 ∧ x 0 ≤ b.1 0)
      = C.filter (fun b => b.2 = 0 ∧ b.1 1 = (x + e 0) 1 ∧ (x + e 0) 0 ≤ b.1 0)
        ∪ C.filter (· = (x, 0)) := by
    ext ⟨y, i⟩
    simp only [mem_filter, mem_union, Pi.add_apply, e_zero_zero, e_zero_one, add_zero,
      Prod.mk.injEq, ← and_or_left, and_congr_right_iff]
    intro _
    constructor
    · rintro ⟨hi, h1, h0⟩
      rcases h0.eq_or_lt with h | h
      · refine .inr ⟨funext fun j => ?_, hi⟩
        fin_cases j
        exacts [h.symm, h1]
      · exact .inl ⟨hi, h1, h⟩
    · rintro (⟨hi, h1, h0⟩ | ⟨rfl, hi⟩)
      · exact ⟨hi, h1, by omega⟩
      · exact ⟨hi, rfl, le_rfl⟩
  have hd : Disjoint
      (C.filter fun b => b.2 = 0 ∧ b.1 1 = (x + e 0) 1 ∧ (x + e 0) 0 ≤ b.1 0)
      (C.filter (· = (x, 0))) := by
    refine disjoint_filter.mpr fun b _ hb hbx => ?_
    subst hbx
    simp at hb
  unfold insideSign bondSign
  rw [h, card_union_of_disjoint hd, pow_add, filter_eq']
  split <;> simp

/-- Far to the right there is no bond of `C`. -/
private theorem insideSign_eq_one_of_bound {C : Finset Edge} {N : ℤ}
    (h : ∀ b ∈ C, b.1 0 ≤ N) {x : Point} (hx : N < x 0) : insideSign C x = 1 := by
  rw [insideSign, filter_false_of_mem, card_empty, pow_zero]
  intro b hb hc
  have := h b hb
  omega

private theorem exists_bound (C : Finset Edge) : ∃ N : ℕ, ∀ b ∈ C, ∀ i, |b.1 i| ≤ N :=
  ⟨C.sup fun b => univ.sup fun i => (b.1 i).natAbs, fun b hb i => by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (le_sup (f := fun j => (b.1 j).natAbs) (mem_univ i)).trans
      (le_sup (f := fun b : Edge => univ.sup fun j => (b.1 j).natAbs) hb)⟩

private theorem units_step {a b c d f g : ℤˣ} (hp : a * b * c * d = 1) (h : f * g = d) :
    f * a * (g * b) = c := by
  subst h
  revert hp
  rcases Int.units_eq_one_or a with rfl | rfl <;>
  rcases Int.units_eq_one_or b with rfl | rfl <;>
  rcases Int.units_eq_one_or c with rfl | rfl <;>
  rcases Int.units_eq_one_or f with rfl | rfl <;>
  rcases Int.units_eq_one_or g with rfl | rfl <;> decide

/-- **An even set of bonds is a domain wall**: `insideSign C` changes sign across exactly the bonds
of `C`. -/
theorem insideSign_mul_insideSign {C : Finset Edge} (hC : IsEvenBondSet C) (b : Edge) :
    insideSign C b.1 * insideSign C (b.1 + e b.2) = bondSign C b := by
  obtain ⟨x, i⟩ := b
  fin_cases i
  · change insideSign C x * insideSign C (x + e 0) = bondSign C (x, 0)
    rw [insideSign_horizontal C x, mul_right_comm, Int.units_mul_self, one_mul]
  change insideSign C x * insideSign C (x + e 1) = bondSign C (x, 1)
  -- Induction on the distance to a column to the right of all bonds.
  obtain ⟨N, hN⟩ := exists_bound C
  have hN0 : ∀ b ∈ C, b.1 0 ≤ (N : ℤ) := fun b hb => (abs_le.mp (hN b hb 0)).2
  suffices ∀ n : ℕ, ∀ x : Point, (N : ℤ) < x 0 + n →
      insideSign C x * insideSign C (x + e 1) = bondSign C (x, 1) by
    exact this (N + 1 - x 0).toNat x (by omega)
  intro n
  induction n with
  | zero =>
    intro x hx
    rw [Nat.cast_zero, add_zero] at hx
    have : (x, (1 : Fin 2)) ∉ C := fun h => by
      have := hN0 _ h
      change x 0 ≤ (N : ℤ) at this
      omega
    rw [insideSign_eq_one_of_bound hN0 hx, insideSign_eq_one_of_bound hN0 (by simpa using hx),
      bondSign, ite_eq_right this, one_mul]
  | succ n ih =>
    intro x hx
    have h := ih (x + e 0) (by push_cast at hx; simp; omega)
    have hp := hC x
    rw [prod_plaquette] at hp
    have hcomm : x + e 0 + e 1 = x + e 1 + e 0 := add_right_comm _ _ _
    rw [insideSign_horizontal C x, insideSign_horizontal C (x + e 1), ← hcomm]
    exact units_step hp h

/-- If every bond of `C` has an end in the box `[-N, N]²`, then `insideSign C` is `1` outside the
box. -/
theorem insideSign_eq_one_of_outside {C : Finset Edge} (hC : IsEvenBondSet C) {N : ℤ}
    (h : ∀ b ∈ C, (∀ i, |b.1 i| ≤ N) ∨ ∀ i, |(b.1 + e b.2) i| ≤ N) {x : Point}
    (hx : ¬∀ i, |x i| ≤ N) : insideSign C x = 1 := by
  -- Rows outside the box contain no horizontal bond of `C`.
  have hrow : ∀ y : Point, ¬|y 1| ≤ N → insideSign C y = 1 := by
    intro y hy
    rw [insideSign, filter_false_of_mem, card_empty, pow_zero]
    rintro ⟨z, i⟩ hb ⟨rfl : i = 0, h1 : z 1 = y 1, -⟩
    rcases h _ hb with h | h
    · exact hy (h1 ▸ h 1)
    · have := h 1
      simp [h1] at this
      exact hy this
  by_cases h1 : |x 1| ≤ N
  swap
  · exact hrow x h1
  have h0 : ¬|x 0| ≤ N := fun h0 => hx fun i => by fin_cases i; exacts [h0, h1]
  rw [abs_le] at h0 h1
  rcases lt_or_ge N (x 0) with hr | hr
  · rw [insideSign, filter_false_of_mem, card_empty, pow_zero]
    rintro ⟨z, i⟩ hb ⟨rfl : i = 0, -, hz : x 0 ≤ z 0⟩
    rcases h _ hb with h | h
    · have := (abs_le.mp (h 0)).2
      change z 0 ≤ N at this
      omega
    · have := (abs_le.mp (h 0)).2
      simp at this
      omega
  -- To the left of the box, go up until the row lies outside.
  have hl : x 0 < -N := by omega
  suffices ∀ n : ℕ, ∀ y : Point, y 0 < -N → N < y 1 + n → insideSign C y = 1 by
    exact this (N + 1 - x 1).toNat x hl (by omega)
  have hout : ∀ y : Point, N < y 1 → insideSign C y = 1 := fun y hy =>
    hrow y fun h => by have := (abs_le.mp h).2; omega
  intro n
  induction n with
  | zero => intro y _ hy; exact hout y (by simpa using hy)
  | succ n ih =>
    intro y hy0 hy
    have hup := ih (y + e 1) (by simpa using hy0) (by push_cast at hy; simp; omega)
    have hb : (y, (1 : Fin 2)) ∉ C := fun hb => by
      rcases h _ hb with h | h
      · have := (abs_le.mp (h 0)).1
        change -N ≤ y 0 at this
        omega
      · have := (abs_le.mp (h 0)).1
        simp at this
        omega
    have := insideSign_mul_insideSign hC (y, 1)
    rwa [hup, mul_one, bondSign, ite_eq_right hb] at this

/-! ### The dual lattice -/

/-- The edge of the dual lattice that crosses the bond `b`. The vertex `p` of the dual lattice is
the plaquette with lower left corner `p`. -/
def dualEdge (b : Edge) : Sym2 Point := s(b.1 - e (1 - b.2), b.1)

theorem dualEdge_injective : Function.Injective dualEdge := by
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h2
    have h3 := sub_right_injective h1
    have : 1 - i = 1 - j := by
      by_contra hne
      have := congrFun h3 (1 - i)
      simp [e, hne] at this
    rw [sub_right_inj.mp this]
  · exfalso
    dsimp only at h1 h2
    have := congrFun h1 (1 - i)
    rw [h2] at this
    simp [e, Pi.single_apply] at this
    split at this <;> omega

theorem mem_dualEdge {p : Point} {b : Edge} : p ∈ dualEdge b ↔ b ∈ plaquette p := by
  obtain ⟨x, i⟩ := b
  simp only [dualEdge, Sym2.mem_iff, plaquette, mem_insert, mem_singleton, Prod.mk.injEq,
    eq_sub_iff_add_eq]
  fin_cases i <;> simp [eq_comm, or_comm]

/-- A step in one of the four directions. -/
abbrev Direction := Fin 2 × Bool

/-- The vector of a step. -/
def stepVec (δ : Direction) : Point := if δ.2 then e δ.1 else -e δ.1

/-- The dual edges of the path that starts at `v` and takes the given steps. -/
def pathEdges : Point → List Direction → List (Sym2 Point)
  | _, [] => []
  | v, δ :: l => s(v, v + stepVec δ) :: pathEdges (v + stepVec δ) l

/-- The bonds crossed by the dual path from `v` with the given steps. -/
noncomputable def crossedBonds (v : Point) (l : List Direction) : Finset Edge :=
  (pathEdges v l).toFinset.preimage dualEdge dualEdge_injective.injOn

/-- The bond sets crossed by the dual paths of `n` steps that start at a vertex `(k, 0)` with
`k < n`. -/
noncomputable def contours (n : ℕ) : Finset (Finset Edge) :=
  (range n ×ˢ univ).image fun p : ℕ × (Fin n → Direction) =>
    crossedBonds (Pi.single 0 (p.1 : ℤ)) (List.ofFn p.2)

/-- **There are at most `n 4ⁿ` contours of length `n`.** -/
theorem card_contours_le (n : ℕ) : (contours n).card ≤ n * 4 ^ n :=
  card_image_le.trans_eq <| by simp [Fintype.card_prod]

/-! ### Extraction of a cycle -/

/-- The graph in the dual lattice formed by the edges that cross the bonds of `C`. -/
private def dualGraph (C : Finset Edge) : SimpleGraph Point :=
  fromEdgeSet (C.image dualEdge : Set (Sym2 Point))

private theorem dualEdge_not_isDiag (b : Edge) : ¬(dualEdge b).IsDiag := by
  rw [dualEdge, Sym2.mk_isDiag_iff]
  intro h
  have := congrFun h (1 - b.2)
  simp [e] at this

private theorem dualGraph_adj {C : Finset Edge} {u v : Point} :
    (dualGraph C).Adj u v ↔ ∃ b ∈ C, dualEdge b = s(u, v) := by
  simp only [dualGraph, fromEdgeSet_adj, coe_image, Set.mem_image, mem_coe]
  refine and_iff_left_of_imp fun ⟨b, _, hb⟩ h => ?_
  exact dualEdge_not_isDiag b (hb ▸ Sym2.mk_isDiag_iff.mpr h)

/-- In a nonempty even set the dual graph contains a cycle. -/
private theorem exists_isCycle {C : Finset Edge} (hC : IsEvenBondSet C) (hne : C.Nonempty) :
    ∃ (v : Point) (w : (dualGraph C).Walk v v), w.IsCycle := by
  classical
  set S : Finset Point := C.biUnion fun b => {b.1 - e (1 - b.2), b.1} with hS
  have hmemS : ∀ b ∈ C, ∀ p ∈ dualEdge b, p ∈ S := fun b hb p hp => by
    rw [hS, mem_biUnion]
    exact ⟨b, hb, by simpa [dualEdge] using hp⟩
  set H := (dualGraph C).induce (S : Set Point) with hH
  have : Nonempty (S : Set Point) := by
    obtain ⟨b, hb⟩ := hne
    exact ⟨⟨b.1, hmemS b hb _ (Sym2.mem_mk_right _ _)⟩⟩
  -- Every vertex has at least two neighbours.
  have hdeg : ∀ p : (S : Set Point), 2 ≤ H.degree p := by
    rintro ⟨p, hp⟩
    obtain ⟨b, hb, hpb⟩ : ∃ b ∈ C, p ∈ dualEdge b := by
      obtain ⟨b, hb, h⟩ := mem_biUnion.mp (mem_coe.mp hp)
      exact ⟨b, hb, by simpa [dualEdge] using h⟩
    have h1 : 1 < ((plaquette p).filter (· ∈ C)).card := by
      have heven : Even ((plaquette p).filter (· ∈ C)).card := by
        have := hC p
        rw [prod_bondSign] at this
        exact (neg_one_pow_eq_one_iff_even (by decide)).mp this
      have hpos : 0 < ((plaquette p).filter (· ∈ C)).card :=
        card_pos.mpr ⟨b, mem_filter.mpr ⟨mem_dualEdge.mp hpb, hb⟩⟩
      obtain ⟨k, hk⟩ := heven
      omega
    obtain ⟨b₁, h₁, b₂, h₂, h12⟩ := one_lt_card.mp h1
    rw [mem_filter, ← mem_dualEdge] at h₁ h₂
    have hnb : ∀ b ∈ C, p ∈ dualEdge b →
        ∃ q : (S : Set Point), H.Adj ⟨p, hp⟩ q ∧ dualEdge b = s(p, q.1) := by
      intro b hb hpb
      obtain ⟨q, hq⟩ := Sym2.mem_iff_exists.mp hpb
      exact ⟨⟨q, hmemS b hb q (hq ▸ Sym2.mem_mk_right _ _)⟩,
        dualGraph_adj.mpr ⟨b, hb, hq⟩, hq⟩
    obtain ⟨q₁, a₁, e₁⟩ := hnb b₁ h₁.2 h₁.1
    obtain ⟨q₂, a₂, e₂⟩ := hnb b₂ h₂.2 h₂.1
    rw [← card_neighborFinset_eq_degree]
    refine one_lt_card.mpr ⟨q₁, (mem_neighborFinset _ _ _).mpr a₁, q₂,
      (mem_neighborFinset _ _ _).mpr a₂, fun h => h12 (dualEdge_injective ?_)⟩
    rw [e₁, e₂, h]
  have hcard : Nat.card (S : Set Point) ≤ H.edgeSet.ncard := by
    have h := H.sum_degrees_eq_twice_card_edges
    have h2 : ∑ _p : (S : Set Point), 2 ≤ ∑ p, H.degree p := sum_le_sum fun p _ => hdeg p
    rw [sum_const, card_univ, smul_eq_mul, h] at h2
    rw [Nat.card_eq_fintype_card, ← coe_edgeFinset, Set.ncard_coe_finset]
    omega
  obtain ⟨v, w, hw⟩ := exists_isCycle_of_card_le hcard
  exact ⟨_, w.map (Embedding.induce _).toHom, hw.map Subtype.val_injective⟩

/-- A walk in the dual graph is a path of unit steps. -/
private theorem exists_steps {C : Finset Edge} {u v : Point} (w : (dualGraph C).Walk u v) :
    ∃ l : List Direction, l.length = w.length ∧ pathEdges u l = w.edges := by
  induction w with
  | nil => exact ⟨[], rfl, rfl⟩
  | @cons u x v h w ih =>
    obtain ⟨l, hl, he⟩ := ih
    obtain ⟨δ, hδ⟩ : ∃ δ, u + stepVec δ = x := by
      obtain ⟨⟨y, i⟩, -, hb⟩ := dualGraph_adj.mp h
      rcases Sym2.eq_iff.mp hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨(1 - i, true), by simp [stepVec]⟩
      · exact ⟨(1 - i, false), by simp [stepVec, sub_eq_add_neg]⟩
    refine ⟨δ :: l, by simp [hl], ?_⟩
    rw [pathEdges, hδ, he, Walk.edges_cons]

/-- A walk of length `n` moves at most `n` in the direction of `e_0`. -/
private theorem abs_sub_le_length {C : Finset Edge} {u v p : Point}
    (w : (dualGraph C).Walk u v) (hp : p ∈ w.support) : |p 0 - u 0| ≤ w.length := by
  induction w with
  | nil => simp_all
  | @cons u x v h w ih =>
    rw [Walk.support_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp only [sub_self, abs_zero]
      exact Int.natCast_nonneg _
    have hstep : |x 0 - u 0| ≤ 1 := by
      obtain ⟨⟨y, i⟩, -, hb⟩ := dualGraph_adj.mp h
      have : |e (1 - i) 0| ≤ 1 := by
        rw [e, Pi.single_apply]; split <;> simp
      rcases Sym2.eq_iff.mp hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa using this
      · simpa using this
    have := abs_sub_le (p 0) (x 0) (u 0)
    have := ih hp
    rw [Walk.length_cons]
    push_cast
    omega

private theorem insideSign_sdiff {C c : Finset Edge} (h : c ⊆ C) (x : Point) :
    insideSign (C \ c) x * insideSign c x = insideSign C x := by
  unfold insideSign
  rw [← pow_add, ← card_union_of_disjoint (disjoint_filter_filter sdiff_disjoint),
    ← filter_union, sdiff_union_of_subset h]

private theorem isEvenBondSet_sdiff {C c : Finset Edge} (h : c ⊆ C) (hC : IsEvenBondSet C)
    (hc : IsEvenBondSet c) : IsEvenBondSet (C \ c) := fun p => by
  have : ∀ b, bondSign (C \ c) b = bondSign C b * bondSign c b := fun b => by
    unfold bondSign
    by_cases h1 : b ∈ c
    · simp [h1, h h1]
    · simp [h1]
  simp only [this, prod_mul_distrib, hC p, hc p, mul_one]

/-- A nonempty even set contains a nonempty even set that is crossed by a single cycle. -/
private theorem exists_cycle_subset {C : Finset Edge} (hC : IsEvenBondSet C) (hne : C.Nonempty) :
    ∃ c ⊆ C, c.Nonempty ∧ IsEvenBondSet c ∧ ∃ (v : Point) (w : (dualGraph C).Walk v v),
      w.length = c.card ∧ c.image dualEdge = w.edges.toFinset := by
  classical
  obtain ⟨v, w, hw⟩ := exists_isCycle hC hne
  set c := C.filter fun b => dualEdge b ∈ w.edges with hc
  have himg : c.image dualEdge = w.edges.toFinset := by
    ext s
    rw [mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact (mem_filter.mp hb).2
    · intro hs
      induction s using Sym2.ind with
      | _ x y =>
        obtain ⟨b, hb, h⟩ := dualGraph_adj.mp (w.adj_of_mem_edges hs)
        exact ⟨b, mem_filter.mpr ⟨hb, h ▸ hs⟩, h⟩
  have hlen : w.length = c.card := by
    rw [← card_image_of_injective c dualEdge_injective, himg,
      List.toFinset_card_of_nodup hw.isTrail.edges_nodup, Walk.length_edges]
  refine ⟨c, filter_subset _ _, ?_, fun p => ?_, v, w, hlen, himg⟩
  · rw [← card_pos, ← hlen]
    have := hw.three_le_length
    omega
  rw [prod_bondSign, neg_one_pow_eq_one_iff_even (by decide)]
  have hcount : ((plaquette p).filter (· ∈ c)).card = w.edges.countP (p ∈ ·) := by
    have h1 : ((plaquette p).filter (· ∈ c)).image dualEdge
        = (c.image dualEdge).filter (p ∈ ·) := by
      rw [filter_image]
      congr 1
      ext b
      simp [mem_dualEdge, and_comm]
    rw [← card_image_of_injective _ dualEdge_injective, h1, himg, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (hw.isTrail.edges_nodup.filter _), List.toFinset_filter]
    simp
  rw [hcount, hw.isTrail.even_countP_edges_iff]
  exact fun h => absurd rfl h

/-- **An even set around the origin contains a contour around the origin.** If `insideSign B` is
`-1` at the origin, there is an even `C ⊆ B` with the same property that belongs to
`contours C.card`. -/
theorem exists_contour {B : Finset Edge} (hB : IsEvenBondSet B) (h0 : insideSign B 0 = -1) :
    ∃ C ⊆ B, IsEvenBondSet C ∧ insideSign C 0 = -1 ∧ C ∈ contours C.card := by
  classical
  -- Take an even subset around the origin with as few bonds as possible.
  obtain ⟨C, hCmem, hmin⟩ := exists_min_image
    (B.powerset.filter fun C => IsEvenBondSet C ∧ insideSign C 0 = -1) card
    ⟨B, mem_filter.mpr ⟨mem_powerset_self B, hB, h0⟩⟩
  rw [mem_filter, mem_powerset] at hCmem
  obtain ⟨hCB, hC, hC0⟩ := hCmem
  have hne : C.Nonempty := by
    refine nonempty_of_ne_empty ?_
    rintro rfl
    simp [insideSign] at hC0
  obtain ⟨c, hcC, hcne, hc, v, w, hlen, himg⟩ := exists_cycle_subset hC hne
  have hcC' : c = C := by
    by_contra hne'
    have hlt : c.card < C.card := card_lt_card (hcC.ssubset_of_ne hne')
    rcases Int.units_eq_one_or (insideSign c 0) with h | h
    · have hd : insideSign (C \ c) 0 = -1 := by
        have := insideSign_sdiff hcC 0
        rwa [h, mul_one, hC0] at this
      have := hmin (C \ c) (mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans hCB),
        isEvenBondSet_sdiff hcC hC hc, hd⟩)
      rw [card_sdiff_of_subset hcC] at this
      have := hcne.card_pos
      omega
    · have := hmin c (mem_filter.mpr ⟨mem_powerset.mpr (hcC.trans hCB), hc, h⟩)
      omega
  subst hcC'
  refine ⟨c, hCB, hC, hC0, ?_⟩
  -- The cycle meets the ray to the right of the origin.
  obtain ⟨b, hb, hb0, hb1, hbr⟩ : ∃ b ∈ c, b.2 = 0 ∧ b.1 1 = 0 ∧ 0 ≤ b.1 0 := by
    by_contra h
    rw [insideSign, filter_false_of_mem, card_empty, pow_zero] at hC0
    · exact absurd hC0 (by decide)
    · exact fun b hb hc => h ⟨b, hb, by simpa using hc⟩
  -- It also meets the line to the left of the origin.
  obtain ⟨b', hb', hb0', hb1', hbl⟩ : ∃ b ∈ c, b.2 = 0 ∧ b.1 1 = 0 ∧ b.1 0 < 0 := by
    by_contra h
    obtain ⟨N, hN⟩ := exists_bound c
    set x : Point := Pi.single 0 (-(N : ℤ) - 1) with hx
    have h1 : insideSign c x = 1 := by
      refine insideSign_eq_one_of_outside hC (N := N) (fun b hb => .inl (hN b hb)) fun h => ?_
      have := (abs_le.mp (h 0)).1
      simp [hx] at this
    have h2 : insideSign c x = insideSign c 0 := by
      unfold insideSign
      congr 2
      refine filter_congr fun b hb => and_congr_right fun hb2 => ?_
      have hx1 : x 1 = 0 := by simp [hx]
      have hx0 : x 0 = -(N : ℤ) - 1 := by simp [hx]
      rw [hx1, hx0, Pi.zero_apply, Pi.zero_apply]
      refine and_congr_right fun hb1 => ⟨fun _ => ?_, fun _ => ?_⟩
      · exact not_lt.mp fun hlt => h ⟨b, hb, hb2, hb1, hlt⟩
      · have := (abs_le.mp (hN b hb 0)).1
        omega
    rw [h2, hC0] at h1
    exact absurd h1 (by decide)
  have hmem : ∀ b ∈ c, dualEdge b ∈ w.edges := fun b hb => by
    rw [← List.mem_toFinset, ← himg]
    exact mem_image_of_mem _ hb
  have hsupp : ∀ b ∈ c, b.1 ∈ w.support := fun b hb =>
    w.mem_support_of_mem_edges (hmem b hb) (Sym2.mem_mk_right _ _)
  -- Start the cycle at the crossing with the ray.
  set w' := w.rotate b.1 (hsupp b hb) with hw'
  have hrot := w.rotate_edges b.1 (hsupp b hb)
  have hb1v : b.1 = Pi.single 0 (b.1 0) := by
    funext j
    fin_cases j
    · simp
    · simpa using hb1
  have hk : b.1 0 < c.card := by
    have hs : b'.1 ∈ w'.support :=
      w'.mem_support_of_mem_edges (hrot.mem_iff.mpr (hmem b' hb')) (Sym2.mem_mk_right _ _)
    have := abs_sub_le_length w' hs
    rw [hw', Walk.length_rotate, hlen] at this
    have := (abs_le.mp this).1
    omega
  obtain ⟨l, hl, hle⟩ := exists_steps w'
  rw [hw', Walk.length_rotate, hlen] at hl
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin c.card → Direction, List.ofFn δ = l :=
    ⟨fun i => l[i.1]'(by omega), List.ext_getElem (by simp [hl]) fun _ _ _ => by simp⟩
  refine mem_image.mpr ⟨((b.1 0).toNat, δ), ?_, ?_⟩
  · simp only [mem_product, mem_range, mem_univ, and_true]
    omega
  have hcast : (((b.1 0).toNat : ℕ) : ℤ) = b.1 0 := Int.toNat_of_nonneg hbr
  ext a
  dsimp only
  rw [crossedBonds, mem_preimage, List.mem_toFinset, hδ, hcast, ← hb1v, hle, hrot.mem_iff,
    ← List.mem_toFinset, ← himg, mem_image]
  exact ⟨fun ⟨a', ha', h⟩ => dualEdge_injective h ▸ ha', fun ha => ⟨a, ha, rfl⟩⟩

/-! ### The bonds that leave a set -/

/-- The bonds with exactly one end in `S`. -/
def boundaryBonds (S : Finset Point) : Finset Edge :=
  (univ.biUnion fun i => S.image (fun x => (x, i)) ∪ S.image (fun x => (x - e i, i))).filter
    fun b => ¬(b.1 ∈ S ↔ b.1 + e b.2 ∈ S)

theorem mem_boundaryBonds {S : Finset Point} {b : Edge} :
    b ∈ boundaryBonds S ↔ ¬(b.1 ∈ S ↔ b.1 + e b.2 ∈ S) := by
  rw [boundaryBonds, mem_filter, and_iff_right_iff_imp]
  intro h
  refine mem_biUnion.2 ⟨b.2, mem_univ _, mem_union.2 ?_⟩
  by_cases h1 : b.1 ∈ S
  · exact Or.inl (mem_image.2 ⟨b.1, h1, rfl⟩)
  have h2 : b.1 + e b.2 ∈ S := by_contra fun h2 => h (iff_of_false h1 h2)
  exact Or.inr (mem_image.2 ⟨_, h2, by simp⟩)

/-- The sign that is `-1` on `S`. -/
def setSign (S : Finset Point) (x : Point) : ℤˣ := if x ∈ S then -1 else 1

theorem bondSign_boundaryBonds (S : Finset Point) (b : Edge) :
    bondSign (boundaryBonds S) b = setSign S b.1 * setSign S (b.1 + e b.2) := by
  unfold bondSign setSign
  simp only [mem_boundaryBonds]
  by_cases h1 : b.1 ∈ S <;> by_cases h2 : b.1 + e b.2 ∈ S <;> simp [h1, h2]

/-- The bonds that leave a set form an even set. -/
theorem isEvenBondSet_boundaryBonds (S : Finset Point) :
    IsEvenBondSet (boundaryBonds S) := fun q => by
  have hcomm : q + e 0 + e 1 = q + e 1 + e 0 := add_right_comm _ _ _
  rw [prod_plaquette]
  simp only [bondSign_boundaryBonds, hcomm]
  generalize setSign S q = a
  generalize setSign S (q + e 0) = b
  generalize setSign S (q + e 1) = c
  generalize setSign S (q + e 1 + e 0) = f
  rcases Int.units_eq_one_or a with rfl | rfl <;>
  rcases Int.units_eq_one_or b with rfl | rfl <;>
  rcases Int.units_eq_one_or c with rfl | rfl <;>
  rcases Int.units_eq_one_or f with rfl | rfl <;> decide

/-- The function that changes sign across the boundary of `S` is the sign of `S`. -/
theorem insideSign_boundaryBonds (S : Finset Point) (x : Point) :
    insideSign (boundaryBonds S) x = setSign S x := by
  have heven := isEvenBondSet_boundaryBonds S
  set f : Point → ℤˣ := fun y => insideSign (boundaryBonds S) y * setSign S y with hf
  have hstep : ∀ i, Function.Periodic f (e i) := fun i y => by
    have h := insideSign_mul_insideSign heven (y, i)
    rw [bondSign_boundaryBonds] at h
    simp only [hf]
    revert h
    generalize insideSign (boundaryBonds S) y = a
    generalize insideSign (boundaryBonds S) (y + e i) = b
    generalize setSign S y = c
    generalize setSign S (y + e i) = d
    rcases Int.units_eq_one_or a with rfl | rfl <;>
    rcases Int.units_eq_one_or b with rfl | rfl <;>
    rcases Int.units_eq_one_or c with rfl | rfl <;>
    rcases Int.units_eq_one_or d with rfl | rfl <;> decide
  -- far away both signs are `1`
  obtain ⟨M, hM⟩ := exists_bound (boundaryBonds S ∪ S.image fun x => (x, 0))
  set z : Point := ![(M : ℤ) + 1, 0] with hz
  have hfar : ¬∀ i, |z i| ≤ (M : ℤ) := fun h => by
    have := (le_abs_self _).trans (h 0)
    simp [hz] at this
  have hfz : f z = 1 := by
    have h1 : insideSign (boundaryBonds S) z = 1 := insideSign_eq_one_of_outside heven (N := M)
      (fun b hb => Or.inl (hM _ (mem_union_left _ hb))) hfar
    have h2 : setSign S z = 1 :=
      ite_eq_right fun h => hfar (hM (z, 0) (mem_union_right _ (mem_image_of_mem _ h)))
    simp only [hf, h1, h2, mul_one]
  have constant : ∀ y : Point, f y = f 0 := fun y => by
    have hy : y = 0 + y 0 • e 0 + y 1 • e 1 := by
      funext k
      fin_cases k <;> simp
    conv_lhs => rw [hy]
    rw [(hstep 1).zsmul (y 1), (hstep 0).zsmul (y 0)]
  have h := (constant x).trans ((constant z).symm.trans hfz)
  simp only [hf] at h
  exact (mul_eq_one_iff_eq_inv.1 h).trans (Int.units_inv_eq_self _)

end PhysicsMath.Mathematics.PlanarContours
