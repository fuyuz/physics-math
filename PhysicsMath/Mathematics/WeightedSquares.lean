module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# The square of a sum of two terms with weights

The inequality of Cauchy and Schwarz for two terms with positive weights, and that of Young.

## Main results
- `sq_sqrt_mul_add_le`: `(√a x + √b y)² ≤ (a/p + b/q)(p x² + q y²)`
- `sq_add_le_one_add_mul`: `(a + b)² ≤ (1 + s) a² + (1 + 1/s) b²`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

/-- Cauchy–Schwarz for two amplitudes with the weights `p` and `q`. -/
theorem sq_sqrt_mul_add_le {a b p q : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (x y : ℝ) : (√a * x + √b * y) ^ 2 ≤ (a / p + b / q) * (p * x ^ 2 + q * y ^ 2) := by
  have e : (a / p + b / q) * (p * x ^ 2 + q * y ^ 2) - (√a * x + √b * y) ^ 2
      = (√a * q * y - √b * p * x) ^ 2 / (p * q) := by
    have sa := Real.sq_sqrt ha
    have sb := Real.sq_sqrt hb
    field_simp
    linear_combination (-(p * q * x ^ 2) - q ^ 2 * y ^ 2) * sa
      - (p ^ 2 * x ^ 2 + p * q * y ^ 2) * sb
  have : 0 ≤ (√a * q * y - √b * p * x) ^ 2 / (p * q) :=
    div_nonneg (sq_nonneg _) (mul_pos hp hq).le
  linarith

/-- Young's inequality with a weight: `(a + b)² ≤ (1 + s) a² + (1 + 1/s) b²`. -/
theorem sq_add_le_one_add_mul {s : ℝ} (hs : 0 < s) (a b : ℝ) :
    (a + b) ^ 2 ≤ (1 + s) * a ^ 2 + (1 + s⁻¹) * b ^ 2 := by
  have e : (1 + s) * a ^ 2 + (1 + s⁻¹) * b ^ 2 - (a + b) ^ 2 = (s * a - b) ^ 2 / s := by
    field_simp
    ring
  have : 0 ≤ (s * a - b) ^ 2 / s := div_nonneg (sq_nonneg _) hs.le
  linarith

end PhysicsMath.Mathematics
