module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Basic.Real.Basic

/-!
# The first two Bonferroni bounds for a product

For `a i ∈ [0, 1]`,
`1 - ∑ a i ≤ ∏ (1 - a i) ≤ 1 - ∑ a i + ∑_{i<j} a i a j`.

## Main results
- `one_sub_sum_le_prod_one_sub`
- `prod_one_sub_le`
- `sum_Ioi_eq_half_sum_erase`: a sum over unordered pairs
-/

@[expose] public section

open Finset

namespace PhysicsMath.Mathematics

variable {n : ℕ} {a : Fin n → ℝ}

/-- `1 - ∑ a i ≤ ∏ (1 - a i)` for `a i ∈ [0, 1]`. -/
theorem one_sub_sum_le_prod_one_sub (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ 1) :
    1 - ∑ i, a i ≤ ∏ i, (1 - a i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (a := fun i => a i.succ) (fun i => h0 _) (fun i => h1 _)
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
    have hS : 0 ≤ ∑ i : Fin n, a i.succ := sum_nonneg fun i _ => h0 _
    have := mul_le_mul_of_nonneg_left h (sub_nonneg.2 (h1 0))
    nlinarith [mul_nonneg (h0 0) hS]

/-- `∏ (1 - a i) ≤ 1 - ∑ a i + ∑_{i<j} a i a j` for `a i ∈ [0, 1]`. -/
theorem prod_one_sub_le (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ 1) :
    ∏ i, (1 - a i) ≤ 1 - ∑ i, a i + ∑ i, ∑ j ∈ Ioi i, a i * a j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (a := fun i => a i.succ) (fun i => h0 _) (fun i => h1 _)
    have hlow := one_sub_sum_le_prod_one_sub (a := fun i => a i.succ) (fun i => h0 _)
      (fun i => h1 _)
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ (n := n)]
    simp only [Fin.sum_Ioi_zero, Fin.sum_Ioi_succ]
    rw [← mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left hlow (h0 0)]

/-- The sum over unordered pairs is half the sum over ordered pairs. -/
theorem sum_Ioi_eq_half_sum_erase {f : Fin n → Fin n → ℝ} (hf : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j ∈ Ioi i, f i j = (∑ i, ∑ j ∈ univ.erase i, f i j) / 2 := by
  have h1 : ∀ i : Fin n, ∑ j ∈ univ.erase i, f i j
      = ∑ j ∈ Ioi i, f i j + ∑ j ∈ Iio i, f i j := by
    intro i
    rw [← sum_union (disjoint_left.2 fun j h1 h2 => lt_asymm (mem_Ioi.1 h1) (mem_Iio.1 h2))]
    congr 1
    ext j
    simp [lt_or_lt_iff_ne, ne_comm]
  have h2 : ∑ i : Fin n, ∑ j ∈ Iio i, f i j = ∑ i, ∑ j ∈ Ioi i, f i j := by
    rw [sum_comm' (s' := fun j => Ioi j) (t' := univ) (fun i j => by simp)]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => hf _ _
  simp only [h1, sum_add_distrib, h2]
  ring

end PhysicsMath.Mathematics
