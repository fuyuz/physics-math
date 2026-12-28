module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination

/-!
# The expansion of `√(p² + m²)` for large `p`

`√(p² + m²) = p + m²/(2p) - …`, with an explicit bound for the error. Pure mathematics; no
physical assumption is used.

## Main results
- `sqrt_sq_add_sq_sub_bounds`: `-m⁴/(8p³) ≤ √(p² + m²) - (p + m²/(2p)) ≤ 0` for `p > 0`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

/-- `√(p² + m²)` differs from `p + m²/(2p)` by at most `m⁴/(8p³)`, and is not larger. -/
theorem sqrt_sq_add_sq_sub_bounds {p : ℝ} (hp : 0 < p) (m : ℝ) :
    -(m ^ 4 / (8 * p ^ 3)) ≤ √(p ^ 2 + m ^ 2) - (p + m ^ 2 / (2 * p)) ∧
      √(p ^ 2 + m ^ 2) - (p + m ^ 2 / (2 * p)) ≤ 0 := by
  set e := √(p ^ 2 + m ^ 2) with he
  have hsq : e ^ 2 = p ^ 2 + m ^ 2 := Real.sq_sqrt (by positivity)
  have hpe : p ≤ e := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg m))
  have hm : m ^ 2 = (e - p) * (e + p) := by linear_combination -hsq
  have key : e - (p + m ^ 2 / (2 * p)) = -((e - p) ^ 2 / (2 * p)) := by
    rw [hm]
    field_simp
    ring
  have h4 : m ^ 4 = (e - p) ^ 2 * (e + p) ^ 2 := by
    rw [← mul_pow, ← hm, ← pow_mul]
  rw [key]
  refine ⟨?_, neg_nonpos.2 (by positivity)⟩
  have h8 : (8 : ℝ) * p ^ 3 = 2 * p * (2 * p) ^ 2 := by ring
  rw [neg_le_neg_iff, h4, h8, div_le_div_iff₀ (by positivity) (by positivity)]
  have hsum : (2 * p) ^ 2 ≤ (e + p) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have := mul_le_mul_of_nonneg_left hsum
    (mul_nonneg (sq_nonneg (e - p)) (by positivity : (0 : ℝ) ≤ 2 * p))
  linear_combination this

end PhysicsMath.Mathematics
