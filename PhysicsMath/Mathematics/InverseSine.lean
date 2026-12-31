module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds

/-!
# The expansion of `1 / sin x` at zero

## Main results
- `inv_sin_sub_bounds`: `0 ≤ 1/sin x - 1/x - x/6 ≤ x³/18` for `0 < x ≤ π/2`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Real

/-- The first two terms of the expansion of `1 / sin x`, with a bound for the remainder. -/
theorem inv_sin_sub_bounds {x : ℝ} (hx : 0 < x) (h : x ≤ π / 2) :
    0 ≤ 1 / sin x - 1 / x - x / 6 ∧ 1 / sin x - 1 / x - x / 6 ≤ x ^ 3 / 18 := by
  have s : 0 < sin x := sin_pos_of_pos_of_lt_pi hx (by linarith [pi_pos])
  have x2 : x ^ 2 ≤ 3 := by
    have : x ≤ 1.6 := by linarith [pi_lt_d2]
    nlinarith
  have low := sin_ge_sub_cube hx.le
  have up := sin_le_sub_cube_add_pow_five hx.le
  have a : 0 ≤ 1 / x + x / 6 := by positivity
  have b : 0 ≤ 1 / x + x / 6 + x ^ 3 / 18 := by positivity
  have first : (1 / x + x / 6) * sin x ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left up a).trans ?_
    have e : (1 / x + x / 6) * (x - x ^ 3 / 6 + x ^ 5 / 120)
        = 1 - x ^ 4 * (14 - x ^ 2) / 720 := by
      field_simp
      ring
    rw [e]
    have : 0 ≤ x ^ 4 * (14 - x ^ 2) := mul_nonneg (by positivity) (by linarith)
    linarith
  have second : 1 ≤ (1 / x + x / 6 + x ^ 3 / 18) * sin x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left low b)
    have e : (1 / x + x / 6 + x ^ 3 / 18) * (x - x ^ 3 / 6)
        = 1 + x ^ 4 * (3 - x ^ 2) / 108 := by
      field_simp
      ring
    rw [e]
    have : 0 ≤ x ^ 4 * (3 - x ^ 2) := mul_nonneg (by positivity) (by linarith)
    linarith
  have l := (le_div_iff₀ s).2 first
  have r := (div_le_iff₀ s).2 second
  constructor <;> linarith

end PhysicsMath.Mathematics
