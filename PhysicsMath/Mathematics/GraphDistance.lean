module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Reachability, distance and transitivity of graphs

## Main definitions
- `IsTransitive`: some automorphism maps any vertex to any other

## Main results
- `mem_of_reachable`: a set that no edge leaves is closed under reachability
- `dist_iso`: automorphisms preserve distances
- `finite_setOf_dist_le`: balls in a connected locally finite graph are finite
-/

@[expose] public section

open SimpleGraph Set

namespace PhysicsMath.Mathematics

variable {V : Type*} {G : SimpleGraph V}

/-- A set of vertices that no edge leaves contains all that is reachable from inside it. -/
theorem mem_of_reachable {H : SimpleGraph V} {C : Set V} {x y : V}
    (h : ∀ a b, a ∈ C → H.Adj a b → b ∈ C) (hx : x ∈ C) (hr : H.Reachable x y) : y ∈ C := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact hx
  | cons hadj _ ih => exact ih (h _ _ hx hadj)

/-- Some automorphism of the graph maps any given site to any other. -/
def IsTransitive (G : SimpleGraph V) : Prop := ∀ x y : V, ∃ g : G ≃g G, g x = y

/-- The distances are preserved by automorphisms. -/
theorem dist_iso (hG : G.Preconnected) (g : G ≃g G) (x y : V) :
    G.dist (g x) (g y) = G.dist x y := by
  have h : ∀ (g : G ≃g G) (x y : V), G.dist (g x) (g y) ≤ G.dist x y := fun g x y => by
    obtain ⟨w, hw⟩ := (hG x y).exists_walk_length_eq_dist
    rw [← hw, ← Walk.length_map g.toHom w]
    exact dist_le _
  refine le_antisymm (h g x y) ?_
  have := h g.symm (g x) (g y)
  rwa [g.symm_apply_apply, g.symm_apply_apply] at this

/-- Balls in a connected locally finite graph are finite. -/
theorem finite_setOf_dist_le [G.LocallyFinite] (hG : G.Preconnected) (o : V) (n : ℕ) :
    {x | G.dist o x ≤ n}.Finite := by
  induction n with
  | zero =>
    refine (finite_singleton o).subset fun x (hx : G.dist o x ≤ 0) => ?_
    exact ((hG o x).dist_eq_zero_iff.1 (Nat.le_zero.1 hx)).symm
  | succ n ih =>
    refine (ih.union (ih.biUnion fun y _ => (G.neighborSet y).toFinite)).subset
      fun x (hx : G.dist o x ≤ n + 1) => ?_
    rcases Nat.lt_or_ge (G.dist o x) (n + 1) with h | h
    · exact Or.inl (show G.dist o x ≤ n by omega)
    obtain ⟨w, hw⟩ := (hG x o).exists_walk_length_eq_dist
    rw [dist_comm] at hw
    cases w with
    | nil => simp at h
    | @cons _ y _ hadj w =>
      rw [Walk.length_cons] at hw
      refine Or.inr (mem_biUnion (x := y) ?_ hadj.symm)
      have := dist_le w.reverse
      rw [Walk.length_reverse] at this
      exact show G.dist o y ≤ n by omega

end PhysicsMath.Mathematics
