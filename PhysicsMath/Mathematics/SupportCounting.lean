module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.InformationTheory.Hamming

/-!
# Counting strings by the size of their support

The strings of length `n` over an alphabet with a zero and `q` letters that have at most `t`
letters different from zero are `∑_{j ≤ t} C(n, j) (q - 1)^j` in number. Pure combinatorics; no
physical assumption is used.

## Main results
- `card_hammingNorm_eq`, `card_hammingNorm_le`
-/

@[expose] public section

open Finset

namespace PhysicsMath.Mathematics

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Zero α]

/-- The strings whose support is a given set. -/
private theorem card_support_eq (S : Finset ι) :
    #(univ.filter fun f : ι → α => (univ.filter fun i => f i ≠ 0) = S)
      = (Fintype.card α - 1) ^ #S := by
  have h : (univ.filter fun f : ι → α => (univ.filter fun i => f i ≠ 0) = S)
      = Fintype.piFinset fun i => if i ∈ S then univ.erase 0 else {0} := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, Finset.ext_iff]
    refine forall_congr' fun i => ?_
    split_ifs with hi <;> simp [hi]
  rw [h, Fintype.card_piFinset]
  simp only [apply_ite card, card_erase_of_mem (mem_univ _), card_univ, card_singleton]
  rw [prod_ite_mem, univ_inter, prod_const]

/-- The strings with exactly `j` letters different from zero. -/
theorem card_hammingNorm_eq (j : ℕ) :
    #(univ.filter fun f : ι → α => hammingNorm f = j)
      = (Fintype.card ι).choose j * (Fintype.card α - 1) ^ j := by
  have h : ∀ f ∈ univ.filter fun f : ι → α => hammingNorm f = j,
      (univ.filter fun i => f i ≠ 0) ∈ (univ : Finset ι).powersetCard j := fun f hf =>
    mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hf).2⟩
  rw [card_eq_sum_card_fiberwise h]
  have h2 : ∀ S ∈ (univ : Finset ι).powersetCard j,
      #((univ.filter fun f : ι → α => hammingNorm f = j).filter
        fun f => (univ.filter fun i => f i ≠ 0) = S) = (Fintype.card α - 1) ^ j := by
    intro S hS
    have hj := (mem_powersetCard.1 hS).2
    rw [filter_filter, ← hj, ← card_support_eq (α := α) S]
    refine congrArg card (filter_congr fun f _ => ⟨And.right, fun h => ⟨?_, h⟩⟩)
    rw [← h]
    rfl
  rw [sum_congr rfl h2, sum_const, card_powersetCard, card_univ, smul_eq_mul]

/-- **The volume of a ball**: the strings with at most `t` letters different from zero. -/
theorem card_hammingNorm_le (t : ℕ) :
    #(univ.filter fun f : ι → α => hammingNorm f ≤ t)
      = ∑ j ∈ range (t + 1), (Fintype.card ι).choose j * (Fintype.card α - 1) ^ j := by
  have h : ∀ f ∈ univ.filter fun f : ι → α => hammingNorm f ≤ t,
      hammingNorm f ∈ range (t + 1) := fun f hf =>
    mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hf).2)
  rw [card_eq_sum_card_fiberwise h]
  refine sum_congr rfl fun j hj => ?_
  rw [filter_filter, ← card_hammingNorm_eq]
  refine congrArg card (filter_congr fun f _ => ⟨And.right, fun h => ⟨?_, h⟩⟩)
  exact h ▸ Nat.le_of_lt_succ (mem_range.1 hj)

end PhysicsMath.Mathematics
