module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The sum over the permutations of four objects

The 24 terms of a sum over `Equiv.Perm (Fin 4)`, written out.

## Main results
- `sum_perm_fin_four`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Equiv

/-- A sum over the permutations of four objects, written out. -/
theorem sum_perm_fin_four {M : Type*} [AddCommMonoid M] (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → M) :
    ∑ σ : Perm (Fin 4), f (σ 0) (σ 1) (σ 2) (σ 3)
      = (f 0 1 2 3 + f 0 1 3 2 + f 0 2 1 3 + f 0 2 3 1 + f 0 3 1 2 + f 0 3 2 1)
        + (f 1 0 2 3 + f 1 0 3 2 + f 1 2 0 3 + f 1 2 3 0 + f 1 3 0 2 + f 1 3 2 0)
        + (f 2 0 1 3 + f 2 0 3 1 + f 2 1 0 3 + f 2 1 3 0 + f 2 3 0 1 + f 2 3 1 0)
        + (f 3 0 1 2 + f 3 0 2 1 + f 3 1 0 2 + f 3 1 2 0 + f 3 2 0 1 + f 3 2 1 0) := by
  have h : (Finset.univ : Finset (Perm (Fin 4))).val.map (fun σ => (σ 0, σ 1, σ 2, σ 3))
      = {(0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3), (0, 2, 3, 1), (0, 3, 1, 2), (0, 3, 2, 1),
        (1, 0, 2, 3), (1, 0, 3, 2), (1, 2, 0, 3), (1, 2, 3, 0), (1, 3, 0, 2), (1, 3, 2, 0),
        (2, 0, 1, 3), (2, 0, 3, 1), (2, 1, 0, 3), (2, 1, 3, 0), (2, 3, 0, 1), (2, 3, 1, 0),
        (3, 0, 1, 2), (3, 0, 2, 1), (3, 1, 0, 2), (3, 1, 2, 0), (3, 2, 0, 1), (3, 2, 1, 0)} := by
    decide
  have h' := congrArg (fun s => (s.map fun x => f x.1 x.2.1 x.2.2.1 x.2.2.2).sum) h
  simp only [Multiset.map_map, Function.comp_def, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton] at h'
  rw [Finset.sum_eq_multiset_sum, h']
  simp only [add_assoc]

end PhysicsMath.Mathematics
