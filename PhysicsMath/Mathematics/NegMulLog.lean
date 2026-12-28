module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# The termwise form of Gibbs' inequality

For `a ≥ 0` and `b ≥ 0` with `b = 0 → a = 0`, `-a log a ≤ -a log b + (b - a)`, with equality only
for `a = b`. Summed or integrated over two probability distributions this is Gibbs' inequality.
Without the condition on the support the right side is infinite in mathematics for `b = 0 < a`,
while in Lean `log 0 = 0`.

## Main results
- `negMulLog_le_sub`: the inequality
- `negMulLog_lt_sub`, `eq_of_negMulLog_eq`: it is strict unless the two numbers are equal
-/

@[expose] public section

open Real

namespace PhysicsMath.Mathematics

/-- The termwise form of Gibbs' inequality. -/
theorem negMulLog_le_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hsupp : b = 0 → a = 0) :
    negMulLog a ≤ -(a * log b) + (b - a) := by
  rcases ha.eq_or_lt with rfl | ha
  · simpa using hb
  have hb : 0 < b := hb.lt_of_ne fun h => ha.ne' (hsupp h.symm)
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hb ha)) ha.le
  rw [log_div hb.ne' ha.ne', mul_sub, mul_sub, mul_div_cancel₀ _ ha.ne'] at h
  rw [negMulLog, neg_mul]
  linarith

/-- The termwise Gibbs inequality is strict unless the two numbers are equal. -/
theorem negMulLog_lt_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hsupp : b = 0 → a = 0)
    (hab : a ≠ b) : negMulLog a < -(a * log b) + (b - a) := by
  rcases ha.eq_or_lt with rfl | ha
  · simpa using hb.lt_of_ne hab
  have hb : 0 < b := hb.lt_of_ne fun h => ha.ne' (hsupp h.symm)
  have hne : b / a ≠ 1 := fun h => hab ((div_eq_one_iff_eq ha.ne').mp h).symm
  have h := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (div_pos hb ha) hne) ha
  rw [log_div hb.ne' ha.ne', mul_sub, mul_sub, mul_div_cancel₀ _ ha.ne'] at h
  rw [negMulLog, neg_mul]
  linarith

/-- Equality in the termwise Gibbs inequality implies that the two numbers are equal. -/
theorem eq_of_negMulLog_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hsupp : b = 0 → a = 0)
    (hab : negMulLog a = -(a * log b) + (b - a)) : a = b :=
  by_contra fun hne => (negMulLog_lt_sub ha hb hsupp hne).ne hab

end PhysicsMath.Mathematics
