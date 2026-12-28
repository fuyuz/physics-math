module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Sums over pairs

No physical assumption is used.
-/

@[expose] public section

namespace PhysicsMath.Mathematics

variable {N : ℕ}

/-- Twice a sum over the pairs `i < j` of a symmetric quantity is the sum over the ordered pairs of
different particles. -/
theorem two_mul_sum_Ioi (f : Fin N → Fin N → ℝ) (hf : ∀ i j, f i j = f j i) :
    2 * ∑ i, ∑ j ∈ Finset.Ioi i, f i j = ∑ i, ∑ j, if i = j then 0 else f i j := by
  have h1 : ∑ i, ∑ j ∈ Finset.Ioi i, f i j = ∑ i, ∑ j, if i < j then f i j else 0 :=
    Finset.sum_congr rfl fun i _ => by
      rw [← Finset.sum_filter, Finset.filter_lt_eq_Ioi]
  have h2 : ∑ i, ∑ j, (if i < j then f i j else 0) = ∑ i, ∑ j, if j < i then f i j else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hf]
  rw [two_mul, h1]
  nth_rewrite 2 [h2]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · rw [ite_eq_left h, ite_eq_right h.not_gt, ite_eq_right h.ne, add_zero]
  · subst h; simp
  · rw [ite_eq_right h.not_gt, ite_eq_left h, ite_eq_right h.ne', zero_add]

end PhysicsMath.Mathematics
