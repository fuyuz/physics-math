module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.GroupTheory.Perm.ClosureSwap

/-!
# The exchanges along the edges of a connected graph

On a connected graph with finitely many vertices, the exchanges of the two ends of an edge generate
all permutations of the vertices. Pure mathematics.

## Main results
- `closure_swap_adj_eq_top`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Equiv

variable {α : Type*} [DecidableEq α] [Finite α]

/-- The transpositions along the edges of a connected graph generate the symmetric group. -/
theorem closure_swap_adj_eq_top {G : SimpleGraph α} (hG : G.Preconnected) :
    Subgroup.closure {σ : Perm α | ∃ x y, G.Adj x y ∧ σ = swap x y} = ⊤ := by
  set B : Set (Perm α) := {σ | ∃ x y, G.Adj x y ∧ σ = swap x y}
  have : MulAction.IsPretransitive (Subgroup.closure B) α := by
    refine ⟨fun x y => ?_⟩
    have h := (G.reachable_iff_reflTransGen x y).1 (hG x y)
    induction h with
    | refl => exact ⟨1, one_smul _ _⟩
    | @tail b c _ hbc ih =>
      obtain ⟨g, hg⟩ := ih
      refine ⟨⟨swap b c, Subgroup.subset_closure ⟨b, c, hbc, rfl⟩⟩ * g, ?_⟩
      rw [mul_smul, hg]
      exact swap_apply_left b c
  refine closure_of_isSwap_of_isPretransitive ?_
  rintro σ ⟨x, y, hxy, rfl⟩
  exact ⟨x, y, hxy.ne, rfl⟩

end PhysicsMath.Mathematics
