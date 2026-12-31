module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The sublevel sets of `c x - d log x`

For `c, d > 0` the set of positive `x` with `c x - d log x ≤ K` lies between two positive numbers.
Pure analysis; no physical assumption is used.

## Main results
- `mem_Icc_of_mul_sub_mul_log_le`
-/

@[expose] public section

open Real Set

namespace PhysicsMath.Mathematics

/-- `c x - d log x ≤ K` bounds `x` from below and from above. -/
theorem mem_Icc_of_mul_sub_mul_log_le {c d K x : ℝ} (hc : 0 < c) (hd : 0 < d) (hx : 0 < x)
    (h : c * x - d * log x ≤ K) :
    x ∈ Icc (exp (-K / d)) (2 * (K + d * log (2 * d / c) - d) / c) := by
  constructor
  · rw [← le_log_iff_exp_le hx, div_le_iff₀ hd]
    have := mul_nonneg hc.le hx.le
    linarith
  · have h1 := log_le_sub_one_of_pos (show 0 < c * x / (2 * d) by positivity)
    rw [show c * x / (2 * d) = x / (2 * d / c) by field_simp,
      log_div hx.ne' (by positivity)] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hd.le
    have e : d * (x / (2 * d / c) - 1) = c * x / 2 - d := by
      field_simp
    rw [e, mul_sub] at h2
    rw [le_div_iff₀ hc]
    linarith

end PhysicsMath.Mathematics
