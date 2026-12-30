module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Steps to the neighbours on a cycle

The matrix of `v ↦ -a v(i) + b (v(i-1) + v(i+1))` on `ZMod N`, and the representatives
`0, …, N-1` of the neighbours. Pure mathematics; no physical assumption is used.

## Main definitions
- `cycleMatrix a b`

## Main results
- `sum_cycleMatrix_mul`
- `val_sub_one`, `apply_val_add_one`
-/

@[expose] public section

open Finset

namespace PhysicsMath.Mathematics

variable {N : ℕ}

/-- The matrix of `v ↦ -a v(i) + b (v(i-1) + v(i+1))` on the cycle of `N` sites. -/
def cycleMatrix (a b : ℝ) (i j : ZMod N) : ℝ :=
  (if j = i then -a else 0) + (if j = i - 1 then b else 0) + (if j = i + 1 then b else 0)

theorem sum_cycleMatrix_mul [NeZero N] (a b : ℝ) (i : ZMod N) (v : ZMod N → ℝ) :
    ∑ j, cycleMatrix a b i j * v j = -a * v i + b * (v (i - 1) + v (i + 1)) := by
  simp only [cycleMatrix, add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_univ,
    ite_true]
  ring

theorem sum_cycleMatrix [NeZero N] (a b : ℝ) (i : ZMod N) :
    ∑ j, cycleMatrix a b i j = -a + 2 * b := by
  have h := sum_cycleMatrix_mul a b i fun _ => (1 : ℝ)
  simp only [mul_one] at h
  rw [h]
  ring

theorem cycleMatrix_nonneg {a b : ℝ} (hb : 0 ≤ b) {i j : ZMod N} (hij : i ≠ j) :
    0 ≤ cycleMatrix a b i j := by
  unfold cycleMatrix
  rw [ite_eq_right hij.symm, zero_add]
  split_ifs <;> linarith

/-- The representative of the left neighbour of a site different from `0`. -/
theorem val_sub_one [NeZero N] {r : ZMod N} (hr : r ≠ 0) : (r - 1).val = r.val - 1 := by
  have h0 : r.val ≠ 0 := fun h => hr ((ZMod.val_eq_zero r).1 h)
  have h : r - 1 = ((r.val - 1 : ℕ) : ZMod N) := by
    rw [Nat.cast_sub (Nat.pos_of_ne_zero h0), ZMod.natCast_zmod_val, Nat.cast_one]
  rw [h, ZMod.val_cast_of_lt]
  have := ZMod.val_lt r
  omega

/-- A function of the representatives with the same value at `0` and `N` has at the right
neighbour the value at the next number. -/
theorem apply_val_add_one [NeZero N] {α : Type*} {g : ℕ → α} (hg : g N = g 0) (r : ZMod N) :
    g (r + 1).val = g (r.val + 1) := by
  have h : r + 1 = ((r.val + 1 : ℕ) : ZMod N) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  rcases (Nat.succ_le_of_lt (ZMod.val_lt r)).eq_or_lt with h1 | h1
  · rw [Nat.succ_eq_add_one] at h1
    rw [h, h1, ZMod.natCast_self, ZMod.val_zero, hg]
  · rw [h, ZMod.val_cast_of_lt h1]

end PhysicsMath.Mathematics
