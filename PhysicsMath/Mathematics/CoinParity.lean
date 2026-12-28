module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Order.SymmDiff
public import PhysicsMath.Mathematics.CoinTosses

/-!
# The parity of the number of heads among chosen coins

For independent coins, the mean of `(-1)^(number of heads in s)` is `∏_{i ∈ s} (1 - 2 p i)`.
Pure mathematics; no physical assumption is used.

## Main results
- `sum_coinWeight_mul_neg_one_pow`: the mean of the parity
- `prod_mul_prod_eq_prod_symmDiff`: for square roots of one, the product of two products is the
  product over the symmetric difference
-/

@[expose] public section

open Finset
open scoped symmDiff

namespace PhysicsMath.Mathematics

variable {ι R : Type*} [DecidableEq ι] [CommRing R]

/-- **The mean parity** of the number of heads among the coins in `s`. -/
theorem sum_coinWeight_mul_neg_one_pow [Fintype ι] (p : ι → R) (s : Finset ι) :
    ∑ S, coinWeight p S * (-1) ^ (s ∩ S).card = ∏ i ∈ s, (1 - 2 * p i) := by
  have h : ∀ S : Finset ι, ((-1 : R)) ^ (s ∩ S).card = ∏ i ∈ S, if i ∈ s then -1 else 1 := by
    intro S
    rw [prod_ite_mem, prod_const, inter_comm]
  simp only [h, sum_coinWeight_mul_prod]
  have h' : ∀ i, 1 - p i + p i * (if i ∈ s then -1 else 1)
      = if i ∈ s then 1 - 2 * p i else 1 := by
    intro i
    split_ifs <;> ring
  simp only [h', prod_ite_mem, univ_inter]

/-- The product of two products of square roots of one runs over the symmetric difference. -/
theorem prod_mul_prod_eq_prod_symmDiff {M : Type*} [CommMonoid M] {x : ι → M}
    (hx : ∀ i, x i * x i = 1) (s t : Finset ι) :
    (∏ i ∈ s, x i) * ∏ i ∈ t, x i = ∏ i ∈ s ∆ t, x i := by
  have h2 : (∏ i ∈ s ∩ t, x i) * ∏ i ∈ s ∩ t, x i = 1 := by
    rw [← prod_mul_distrib, prod_eq_one fun i _ => hx i]
  have h3 : s ∆ t = s \ t ∪ t \ s := rfl
  rw [h3, prod_union disjoint_sdiff_sdiff, ← prod_inter_mul_prod_sdiff s t x,
    ← prod_inter_mul_prod_sdiff t s x, inter_comm t s, mul_mul_mul_comm, h2, one_mul]

/-- The size of the symmetric difference. -/
theorem card_symmDiff_add_two_mul_card_inter (s t : Finset ι) :
    (s ∆ t).card + 2 * (s ∩ t).card = s.card + t.card := by
  have h3 : s ∆ t = s \ t ∪ t \ s := rfl
  have h1 := card_sdiff_add_card_inter s t
  have h2 := card_sdiff_add_card_inter t s
  rw [inter_comm] at h2
  rw [h3, card_union_of_disjoint disjoint_sdiff_sdiff]
  omega

end PhysicsMath.Mathematics
