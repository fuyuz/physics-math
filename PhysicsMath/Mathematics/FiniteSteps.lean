module

public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic

/-!
# Elementary facts about finitely many steps

Pure mathematics; no physical assumption is used.

## Main results
- `eq_apply_zero_of_forall_succ_eq`: a function that does not change from step to step is constant
- `card_filter_zmod_val_mem`: the residues modulo `n` whose value lies in a set below `n`
- `mul_pow_le_pow_of_le_add_one`: one factor `q ≤ 1` makes up for one step of the exponent
-/

@[expose] public section

open Finset

namespace PhysicsMath.Mathematics

/-- A function is constant on a path on which it does not change from step to step. -/
theorem eq_apply_zero_of_forall_succ_eq {α : Type*} (f : ℕ → α) {n : ℕ}
    (h : ∀ k < n, f (k + 1) = f k) {k : ℕ} (hk : k ≤ n) : f k = f 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [h k (by omega), ih (by omega)]

/-- The residues modulo `n` whose value lies in a set `s` of numbers below `n` are as many as
the elements of `s`. -/
theorem card_filter_zmod_val_mem {n : ℕ} [NeZero n] (s : Finset ℕ) (hs : ∀ k ∈ s, k < n) :
    #(univ.filter fun x : ZMod n => x.val ∈ s) = #s := by
  refine card_bij' (fun x _ => x.val) (fun k _ => (k : ZMod n))
    (fun x hx => (mem_filter.1 hx).2) (fun k hk => ?_)
    (fun x _ => ZMod.natCast_zmod_val x) fun k hk => ZMod.val_natCast_of_lt (hs k hk)
  rw [mem_filter_univ, ZMod.val_natCast_of_lt (hs k hk)]
  exact hk

/-- `q · q^{d'} ≤ q^d` for `q ≤ 1` and `d ≤ d' + 1`. -/
theorem mul_pow_le_pow_of_le_add_one {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1) {d d' : ℕ}
    (h : d ≤ d' + 1) : q * q ^ d' ≤ q ^ d := by
  rw [← pow_succ']
  exact pow_le_pow_of_le_one hq0 hq h

end PhysicsMath.Mathematics
