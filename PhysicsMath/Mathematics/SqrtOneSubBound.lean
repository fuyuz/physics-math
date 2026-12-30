module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination

/-!
# The square root of `1 - x` to second order

## Main results
- `abs_sqrt_one_sub_sub_le`: `|√(1-x) - (1 - x/2 - x²/8)| ≤ x³/2` for `0 ≤ x ≤ 1`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

/-- `√(1-x)` differs from `1 - x/2 - x²/8` by at most `x³/2`. -/
theorem abs_sqrt_one_sub_sub_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    |√(1 - x) - (1 - x / 2 - x ^ 2 / 8)| ≤ x ^ 3 / 2 := by
  set r := √(1 - x) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 1 - x := Real.sq_sqrt (sub_nonneg.2 h1)
  have hr1 : r ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have hx : x = 1 - r ^ 2 := by linear_combination hr2
  have h : r - (1 - x / 2 - x ^ 2 / 8) = -((1 - r) ^ 3 * (r + 3) / 8) := by
    rw [hx]
    ring
  have hrx : 1 - r ≤ x := by
    rw [hx]
    nlinarith
  have h2 : (1 - r) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (sub_nonneg.2 hr1) hrx 3
  have h3 : 0 ≤ (1 - r) ^ 3 := pow_nonneg (sub_nonneg.2 hr1) 3
  rw [h, abs_neg, abs_of_nonneg (by positivity)]
  nlinarith

end PhysicsMath.Mathematics
