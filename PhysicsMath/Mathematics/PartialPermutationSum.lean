module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# A partial permutation does not increase the sum of squares

A matrix with entries `0` and `1`, at most one `1` in every row and in every column, is a
contraction. Pure mathematics; no physical assumption is used.

## Main results
- `sum_sq_partialPermutation_le`
-/

@[expose] public section

open Finset

namespace PhysicsMath.Mathematics

/-- `∑ i |∑_{j : f i j} u j|² ≤ ∑ j |u j|²` if the relation `f` is a partial bijection. -/
theorem sum_sq_partialPermutation_le {m : Type*} [Fintype m] (u : m → ℂ) (f : m → m → Prop)
    [∀ i j, Decidable (f i j)] (huniq : ∀ i j k, f i j → f i k → j = k)
    (hinj : ∀ i k j, f i j → f k j → i = k) :
    ∑ i, ‖∑ j, if f i j then u j else 0‖ ^ 2 ≤ ∑ j, ‖u j‖ ^ 2 := by
  have h : ∀ i, ‖∑ j, if f i j then u j else 0‖ ^ 2 = ∑ j, if f i j then ‖u j‖ ^ 2 else 0 := by
    intro i
    by_cases h : ∃ j, f i j
    · obtain ⟨j, hj⟩ := h
      rw [sum_eq_single j, sum_eq_single j, ite_eq_left hj, ite_eq_left hj]
      · exact fun k _ hk => ite_eq_right fun h => hk (huniq i k j h hj)
      · simp
      · exact fun k _ hk => ite_eq_right fun h => hk (huniq i k j h hj)
      · simp
    · rw [not_exists] at h
      simp [h]
  simp only [h]
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : ∃ i, f i j
  · obtain ⟨i, hi⟩ := hj
    rw [sum_eq_single i, ite_eq_left hi]
    · exact fun k _ hk => ite_eq_right fun h => hk (hinj k i j h hi)
    · simp
  · rw [not_exists] at hj
    simp [hj]

end PhysicsMath.Mathematics
