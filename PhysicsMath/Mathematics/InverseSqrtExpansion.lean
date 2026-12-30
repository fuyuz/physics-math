module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Bounds for `1/√(1 - y)`

## Main results
- `le_inv_sqrt_one_sub`: `1 + y/2 + 3 y²/8 ≤ 1/√(1 - y)` for `0 ≤ y < 1`
- `inv_sqrt_one_sub_le_cube`: `1/√(1 - y) ≤ 1 + y/2 + 3 y²/8 + y³` for `0 ≤ y ≤ 1/2`
- `inv_sqrt_one_sub_le_sq`: `1/√(1 - y) ≤ 1 + y/2 + y²` for `0 ≤ y ≤ 1/2`
-/

@[expose] public section

open Real

namespace PhysicsMath.Mathematics

private theorem sqrt_one_sub_data {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 ∧ y = 1 - w ^ 2 ∧ √(1 - y) = w := by
  have h : 0 ≤ 1 - y := by linarith
  refine ⟨√(1 - y), sqrt_pos.2 (by linarith), ?_, ?_, rfl⟩
  · exact sqrt_le_one.2 (by linarith)
  · rw [sq_sqrt h]
    ring

theorem le_inv_sqrt_one_sub {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) :
    1 + y / 2 + 3 * y ^ 2 / 8 ≤ (√(1 - y))⁻¹ := by
  obtain ⟨w, hw, hw1, hy, hs⟩ := sqrt_one_sub_data h0 h1
  rw [hs, inv_eq_one_div, le_div_iff₀ hw, hy]
  have key : 0 ≤ (1 - w) ^ 3 * (3 * w ^ 2 + 9 * w + 8) :=
    mul_nonneg (pow_nonneg (by linarith) 3) (by positivity)
  nlinarith [key]

theorem inv_sqrt_one_sub_le_cube {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) :
    (√(1 - y))⁻¹ ≤ 1 + y / 2 + 3 * y ^ 2 / 8 + y ^ 3 := by
  obtain ⟨w, hw, hw1, hy, hs⟩ := sqrt_one_sub_data h0 (by linarith)
  rw [hs, inv_eq_one_div, div_le_iff₀ hw, hy]
  have hw7 : 7 / 10 ≤ w := by
    have : (1 : ℝ) / 2 ≤ w ^ 2 := by linarith
    nlinarith
  have hp : 3 * w ^ 2 + 9 * w + 8 ≤ 8 * w * (1 + w) ^ 3 := by
    have h2 : (17 / 10 : ℝ) ^ 3 ≤ (1 + w) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 3
    have h3 : 8 * w * (17 / 10 : ℝ) ^ 3 ≤ 8 * w * (1 + w) ^ 3 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith
  have key : (1 - w) ^ 3 * (3 * w ^ 2 + 9 * w + 8) ≤ (1 - w) ^ 3 * (8 * w * (1 + w) ^ 3) :=
    mul_le_mul_of_nonneg_left hp (pow_nonneg (by linarith) 3)
  nlinarith [key]

theorem inv_sqrt_one_sub_le_sq {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) :
    (√(1 - y))⁻¹ ≤ 1 + y / 2 + y ^ 2 := by
  refine (inv_sqrt_one_sub_le_cube h0 h1).trans ?_
  have : y ^ 3 ≤ y ^ 2 * (1 / 2) := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left h1 (sq_nonneg y)
  nlinarith [sq_nonneg y]

end PhysicsMath.Mathematics
