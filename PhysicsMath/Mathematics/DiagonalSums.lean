module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-!
# Sums over several indices of functions of their coincidences

The sum over two indices of a function that only depends on whether they are equal, and the sum
over two pairs of indices of a function that depends on the coincidences within both pairs. Such
sums occur with the moments of random matrices. Pure mathematics; no physical assumption is used.

## Main results
- `sum_sum_ite_eq`
- `sum_sum_sum_sum_ite_eq`
-/

@[expose] public section

open Finset

namespace PhysicsMath.Mathematics

variable {β γ R : Type*} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] [CommRing R]

/-- A sum over two indices of a function that only depends on whether they are equal. -/
theorem sum_sum_ite_eq (a b : R) :
    ∑ i : γ, ∑ k : γ, (if i = k then a else b)
      = Fintype.card γ * (a + (Fintype.card γ - 1) * b) := by
  have e : ∀ i k : γ, (if i = k then a else b) = b + if i = k then a - b else 0 := fun i k => by
    split_ifs <;> ring
  simp only [e, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq, mem_univ,
    ite_true]
  ring

/-- A sum over two pairs of indices of a function that only depends on which indices of each pair
are equal. -/
theorem sum_sum_sum_sum_ite_eq (a b c d : R) :
    ∑ i : β, ∑ k : β, ∑ j : γ, ∑ l : γ,
        (if i = k then (if j = l then a else b) else (if j = l then c else d))
      = Fintype.card β * (Fintype.card γ * (a + (Fintype.card γ - 1) * b)
        + (Fintype.card β - 1) * (Fintype.card γ * (c + (Fintype.card γ - 1) * d))) := by
  have h : ∀ i k : β, ∑ j : γ, ∑ l : γ,
      (if i = k then (if j = l then a else b) else (if j = l then c else d))
      = if i = k then Fintype.card γ * (a + (Fintype.card γ - 1) * b)
        else Fintype.card γ * (c + (Fintype.card γ - 1) * d) := fun i k => by
    split_ifs <;> exact sum_sum_ite_eq _ _
  simp only [h, sum_sum_ite_eq]

end PhysicsMath.Mathematics
