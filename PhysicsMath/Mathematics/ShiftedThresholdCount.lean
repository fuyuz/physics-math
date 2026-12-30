module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Counting the integers that pass a threshold under a shift

The number of integers `j` with `j + a > 0`, minus the number with `j > 0`, is `⌈a⌉`. Both sets
are infinite, but their indicator functions differ only at finitely many integers.

## Main results
- `finsum_indicator_pos_add_sub`: `∑ j, ([0 < j + a] - [0 < j]) = ⌈a⌉`
- `finsum_indicator_neg_add_sub`: `∑ j, ([j + a < 0] - [j < 0]) = -⌊a⌋`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

private theorem finsum_ite_lt_sub (m : ℤ) :
    ∑ᶠ j : ℤ, ((if -m < j then (1 : ℤ) else 0) - (if 0 < j then 1 else 0)) = m := by
  rcases le_total 0 m with hm | hm
  · rw [finsum_eq_sum_of_support_subset _ (s := Finset.Ioc (-m) 0)]
    · have h : ∀ j ∈ Finset.Ioc (-m) 0,
          (if -m < j then (1 : ℤ) else 0) - (if 0 < j then 1 else 0) = 1 := by
        intro j hj
        rw [Finset.mem_Ioc] at hj
        rw [ite_eq_left hj.1, ite_eq_right hj.2.not_gt, sub_zero]
      rw [Finset.sum_congr rfl h, Finset.sum_const, Int.card_Ioc, nsmul_one]
      lia
    · intro j hj
      rw [Function.mem_support] at hj
      rw [Finset.coe_Ioc, Set.mem_Ioc]
      split_ifs at hj <;> lia
  · rw [finsum_eq_sum_of_support_subset _ (s := Finset.Ioc 0 (-m))]
    · have h : ∀ j ∈ Finset.Ioc 0 (-m),
          (if -m < j then (1 : ℤ) else 0) - (if 0 < j then 1 else 0) = -1 := by
        intro j hj
        rw [Finset.mem_Ioc] at hj
        rw [ite_eq_right hj.2.not_gt, ite_eq_left hj.1, zero_sub]
      rw [Finset.sum_congr rfl h, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
      lia
    · intro j hj
      rw [Function.mem_support] at hj
      rw [Finset.coe_Ioc, Set.mem_Ioc]
      split_ifs at hj <;> lia

/-- `∑ j, ([0 < j + a] - [0 < j]) = ⌈a⌉`. -/
theorem finsum_indicator_pos_add_sub (a : ℝ) :
    ∑ᶠ j : ℤ, ((if 0 < (j : ℝ) + a then (1 : ℤ) else 0) - (if 0 < (j : ℝ) then 1 else 0))
      = ⌈a⌉ := by
  have h : ∀ j : ℤ, (0 < (j : ℝ) + a) = (-⌈a⌉ < j) := by
    intro j
    rw [← Int.floor_neg, Int.floor_lt, neg_lt_iff_pos_add]
  simp only [h, Int.cast_pos]
  exact finsum_ite_lt_sub _

/-- `∑ j, ([j + a < 0] - [j < 0]) = -⌊a⌋`. -/
theorem finsum_indicator_neg_add_sub (a : ℝ) :
    ∑ᶠ j : ℤ, ((if (j : ℝ) + a < 0 then (1 : ℤ) else 0) - (if (j : ℝ) < 0 then 1 else 0))
      = -⌊a⌋ := by
  rw [← finsum_comp_equiv (Equiv.neg ℤ), ← Int.ceil_neg, ← finsum_indicator_pos_add_sub]
  refine finsum_congr fun j => ?_
  have h1 : (-(j : ℝ) + a < 0) = (0 < (j : ℝ) + -a) := by
    rw [← neg_pos, neg_add, neg_neg]
  simp only [Equiv.neg_apply, Int.cast_neg, h1, neg_lt_zero]

end PhysicsMath.Mathematics
