module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Sums, products and induction on a cycle

Facts about functions on `ZMod N`, the sites of a cycle. Pure mathematics; no physical assumption
is used.

## Main results
- `sum_cyclic_succ`, `prod_cyclic_succ`: a shift by one site does not change a sum or a product
- `forall_of_cyclic_step`, `forall_of_cyclic_step_back`: induction along the cycle from any site
- `cyclic_sub_le`: a bound for the decrease of a function along the cycle
-/

@[expose] public section

open Finset

namespace PhysicsMath.Mathematics

variable {N : ℕ} [NeZero N]

/-- A shift by one site does not change the sum over a cycle. -/
theorem sum_cyclic_succ {M : Type*} [AddCommMonoid M] (g : ZMod N → M) :
    ∑ i, g (i + 1) = ∑ i, g i :=
  Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) g

/-- A shift by one site does not change the product over a cycle. -/
theorem prod_cyclic_succ {M : Type*} [CommMonoid M] (g : ZMod N → M) :
    ∏ i, g (i + 1) = ∏ i, g i :=
  Equiv.prod_comp (Equiv.addRight (1 : ZMod N)) g

/-- **Induction along a cycle**: a property that holds at one site and passes to the next site
holds everywhere. -/
theorem forall_of_cyclic_step {P : ZMod N → Prop} {i₀ : ZMod N} (h0 : P i₀)
    (h : ∀ i, P i → P (i + 1)) (i : ZMod N) : P i := by
  have hn : ∀ n : ℕ, P (i₀ + n) := fun n => by
    induction n with
    | zero => rwa [Nat.cast_zero, add_zero]
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact h _ ih
  have := hn (i - i₀).val
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this

/-- Induction along a cycle in the backward direction. -/
theorem forall_of_cyclic_step_back {P : ZMod N → Prop} {i₀ : ZMod N} (h0 : P i₀)
    (h : ∀ i, P (i + 1) → P i) (i : ZMod N) : P i := by
  have h1 := forall_of_cyclic_step (P := fun j => P (-j)) (i₀ := -i₀) (by rwa [neg_neg])
    (fun j hj => h _ (by rwa [neg_add, neg_add_cancel_right])) (-i)
  rwa [neg_neg] at h1

theorem sum_range_cyclic (g : ZMod N → ℝ) (i : ZMod N) :
    ∑ k ∈ range N, g (i + k) = ∑ j, g j := by
  refine sum_nbij' (fun k : ℕ => i + (k : ZMod N)) (fun j => (j - i).val) (fun _ _ => mem_univ _)
    (fun j _ => mem_range.2 (ZMod.val_lt _)) (fun k hk => ?_) (fun j _ => ?_) fun _ _ => rfl
  · rw [add_sub_cancel_left, ZMod.val_cast_of_lt (mem_range.1 hk)]
  · rw [ZMod.natCast_zmod_val, add_sub_cancel]

/-- If `x` decreases on the bond `i → i + 1` by at most `T i ≥ 0`, then between any two sites it
decreases by at most the sum of all `T`; the bond before the first site is not used. -/
theorem cyclic_sub_le {x T : ZMod N → ℝ} (hT : ∀ i, 0 ≤ T i) (h : ∀ i, x i - x (i + 1) ≤ T i)
    (i j : ZMod N) : x (i + 1) - x j ≤ ∑ k, T k - T i := by
  have h1 : ∀ n : ℕ, x (i + 1) - x (i + 1 + n) ≤ ∑ k ∈ range (n + 1), T (i + k) - T i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h2 := h (i + 1 + n)
      rw [sum_range_succ]
      have e1 : i + 1 + ((n + 1 : ℕ) : ZMod N) = i + 1 + n + 1 := by push_cast; ring
      have e2 : i + ((n + 1 : ℕ) : ZMod N) = i + 1 + n := by push_cast; ring
      rw [e1, e2]
      linarith
  have h2 := h1 (j - (i + 1)).val
  rw [ZMod.natCast_zmod_val, add_sub_cancel] at h2
  refine h2.trans (sub_le_sub_right ?_ _)
  rw [← sum_range_cyclic T i]
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (ZMod.val_lt _)) fun _ _ _ => hT _

end PhysicsMath.Mathematics
