module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The logarithmic mean is at most the arithmetic mean

`(x - y) log (x / y) ≥ 2 (x - y)² / (x + y)` for positive `x`, `y`. Pure analysis; no physical
assumption is used.

## Main results
- `two_mul_sq_sub_div_add_le`: the inequality
-/

@[expose] public section

open Real

namespace PhysicsMath.Mathematics

private theorem two_mul_sq_sub_div_add_le_of_le {x y : ℝ} (hy : 0 < y) (h : y ≤ x) :
    2 * (x - y) ^ 2 / (x + y) ≤ (x - y) * log (x / y) := by
  have hx : 0 < x := lt_of_lt_of_le hy h
  have hu : 0 ≤ (x - y) / y := div_nonneg (sub_nonneg.mpr h) hy.le
  have h1 := le_log_one_add_of_nonneg hu
  have h2 : 1 + (x - y) / y = x / y := by
    field_simp
    ring
  have h3 : 2 * ((x - y) / y) / ((x - y) / y + 2) = 2 * (x - y) / (x + y) := by
    have hne : x + y ≠ 0 := (add_pos hx hy).ne'
    have e : (x - y) / y + 2 = (x + y) / y := by
      field_simp
      ring
    rw [e]
    field_simp
  rw [h2, h3] at h1
  have h4 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr h)
  refine le_of_eq_of_le ?_ h4
  ring

/-- **`2 (x - y)² / (x + y) ≤ (x - y) log (x / y)`** for positive `x` and `y`. -/
theorem two_mul_sq_sub_div_add_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    2 * (x - y) ^ 2 / (x + y) ≤ (x - y) * log (x / y) := by
  rcases le_total y x with h | h
  · exact two_mul_sq_sub_div_add_le_of_le hy h
  · have h1 := two_mul_sq_sub_div_add_le_of_le hx h
    have h2 : log (y / x) = -log (x / y) := by rw [← log_inv, inv_div]
    have h3 : (x - y) ^ 2 = (y - x) ^ 2 := by ring
    rw [h2] at h1
    rw [h3, add_comm x]
    refine h1.trans_eq ?_
    ring

end PhysicsMath.Mathematics
