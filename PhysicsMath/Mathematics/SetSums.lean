module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic

/-!
# Sums over the sets that meet a given set

A sum of nonnegative terms over the sets that meet `X` is at most the sum, over the elements `x`
of `X`, of the sums over the sets that contain `x`. No physical assumption is used.

## Main results
- `sum_filter_not_disjoint_le`
-/

@[expose] public section

open Finset

namespace PhysicsMath.Mathematics

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The sum over the sets that meet `X` is at most the sum over the elements of `X`. -/
theorem sum_filter_not_disjoint_le {f : Finset α → ℝ} (hf : ∀ Z, 0 ≤ f Z) (X : Finset α) :
    ∑ Z with ¬Disjoint X Z, f Z ≤ ∑ x ∈ X, ∑ Z with x ∈ Z, f Z := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun Z _ => ?_
  have h0 : ∀ x ∈ X, 0 ≤ if x ∈ Z then f Z else 0 := fun x _ => by
    split_ifs
    exacts [hf Z, le_rfl]
  by_cases h : Disjoint X Z
  · rw [ite_eq_right (not_not_intro h)]
    exact sum_nonneg h0
  obtain ⟨x, hxX, hxZ⟩ := not_disjoint_iff.1 h
  rw [ite_eq_left h]
  refine le_trans ?_ (single_le_sum h0 hxX)
  rw [ite_eq_left hxZ]

end PhysicsMath.Mathematics
