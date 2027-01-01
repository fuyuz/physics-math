module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Tactic.LinearCombination

/-!
# A slowly varying sequence is close to its average

If consecutive terms of `g₀, …, g_{M-1}` differ by at most `ε`, then
`|g₀| ≤ |∑ gⱼ| / M + M ε`.

## Main results
- `abs_zero_le_abs_sum_div_add`
-/

@[expose] public section

open Finset

namespace PhysicsMath.Mathematics

theorem abs_zero_le_abs_sum_div_add {g : ℕ → ℝ} {M : ℕ} (hM : 0 < M) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ j, j + 1 < M → |g (j + 1) - g j| ≤ ε) :
    |g 0| ≤ |∑ j ∈ range M, g j| / M + M * ε := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hd : ∀ j, j < M → |g j - g 0| ≤ j * ε := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      calc |g (j + 1) - g 0| ≤ |g (j + 1) - g j| + |g j - g 0| := abs_sub_le _ _ _
        _ ≤ ε + j * ε := add_le_add (h j hj) (ih (by omega))
        _ = (j + 1 : ℕ) * ε := by push_cast; ring
  have hs : |∑ j ∈ range M, (g j - g 0)| ≤ M * (M * ε) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have := sum_le_card_nsmul (range M) (fun j => |g j - g 0|) (M * ε) fun j hj => by
      have hj' := mem_range.1 hj
      exact (hd j hj').trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hj'.le) hε)
    rwa [card_range, nsmul_eq_mul] at this
  have e : (M : ℝ) * g 0 = (∑ j ∈ range M, g j) - ∑ j ∈ range M, (g j - g 0) := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    ring
  have h1 : (M : ℝ) * |g 0| ≤ |∑ j ∈ range M, g j| + M * (M * ε) := by
    rw [← abs_of_pos hM', ← abs_mul, abs_of_pos hM', e]
    exact (abs_sub _ _).trans (add_le_add le_rfl hs)
  rw [div_add' _ _ _ hM'.ne', le_div_iff₀ hM']
  linear_combination h1

end PhysicsMath.Mathematics
