module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

/-!
# Counting the letters of a word

A word is a function from a finite type of positions to an alphabet. Its content, the number of
times each letter occurs, does not change under permutations of the positions, and a sum over the
positions of a function of the letter only depends on the content.

## Main definitions
- `letterCount a x`: the number of positions of `a` with the letter `x`

## Main results
- `sum_letterCount`, `letterCount_comp_perm`, `sum_comp_eq_sum_letterCount`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

/-- The number of positions of the word `a` with the letter `x`. -/
def letterCount (a : ι → α) (x : α) : ℕ :=
  (Finset.univ.filter fun i => a i = x).card

theorem sum_letterCount [Fintype α] (a : ι → α) : ∑ x, letterCount a x = Fintype.card ι :=
  (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm

theorem letterCount_comp_perm (a : ι → α) (π : Equiv.Perm ι) :
    letterCount (a ∘ π) = letterCount a := by
  funext x
  exact Finset.card_equiv π fun i => by simp

theorem sum_comp_eq_sum_letterCount [Fintype α] {R : Type*} [Semiring R] (a : ι → α)
    (q : α → R) : ∑ i, q (a i) = ∑ x, letterCount a x * q x := by
  rw [← Finset.sum_fiberwise Finset.univ a]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [letterCount, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]

end PhysicsMath.Mathematics
