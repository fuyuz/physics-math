module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# The largest cosine of a nontrivial wave on a ring

Pure mathematics; no physical assumption is used.

## Main results
- `cos_two_pi_mul_val_le`: `cos (2πk/N) ≤ cos (2π/N)` for `k ≠ 0` in `ZMod N`
-/

@[expose] public section

open Real

namespace PhysicsMath.Mathematics

/-- Among the waves that are not constant, the longest ones have the largest cosine. -/
theorem cos_two_pi_mul_val_le {N : ℕ} [NeZero N] {k : ZMod N} (hk : k ≠ 0) :
    cos (2 * π * k.val / N) ≤ cos (2 * π / N) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have h1 : (1 : ℝ) ≤ k.val := by
    exact_mod_cast Nat.pos_of_ne_zero fun c => hk ((ZMod.val_eq_zero k).1 c)
  have h2 : (k.val : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt (ZMod.val_lt k)
  have hπ := pi_pos
  rcases le_total (2 * π * k.val / N) π with h3 | h3
  · exact cos_le_cos_of_nonneg_of_le_pi (by positivity) h3
      (div_le_div_of_nonneg_right (le_mul_of_one_le_right two_pi_pos.le h1) hN0.le)
  · rw [← cos_two_pi_sub]
    have h4 : 2 * π / N ≤ 2 * π - 2 * π * k.val / N := by
      rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hN0]
      nlinarith
    exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) h4

end PhysicsMath.Mathematics
