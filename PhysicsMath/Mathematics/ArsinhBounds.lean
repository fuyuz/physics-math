module

public import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# The inverse hyperbolic sine for large arguments

`arsinh y = log (2y) + O(1/y²)`. Pure analysis; no physical assumption is used.
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Real

/-- `log (2y) ≤ arsinh y ≤ log (2y) + 1/(4y²)` for `y > 0`. -/
theorem arsinh_sub_log_two_mul_mem {y : ℝ} (hy : 0 < y) :
    arsinh y - log (2 * y) ∈ Set.Icc 0 (1 / (4 * y ^ 2)) := by
  set s := √(1 + y ^ 2) with hs
  have s2 : s ^ 2 = 1 + y ^ 2 := sq_sqrt (by positivity)
  have sy : y ≤ s := le_sqrt_of_sq_le (by linarith)
  have upper : s ≤ y + 1 / (2 * y) := by
    rw [hs, sqrt_le_left (by positivity)]
    have : (y + 1 / (2 * y)) ^ 2 = y ^ 2 + 1 + 1 / (4 * y ^ 2) := by
      field_simp
      ring
    have : (0 : ℝ) ≤ 1 / (4 * y ^ 2) := by positivity
    linarith
  have h1 : 0 < (y + s) / (2 * y) := by
    have : 0 < y + s := by linarith
    positivity
  have e : arsinh y - log (2 * y) = log ((y + s) / (2 * y)) := by
    rw [arsinh, ← hs, log_div (by linarith) (by positivity)]
  rw [e]
  refine ⟨log_nonneg ((one_le_div (by positivity)).2 (by linarith)),
    (log_le_sub_one_of_pos h1).trans ?_⟩
  rw [div_sub_one (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  have : (y + 1 / (2 * y)) * (4 * y ^ 2) = 4 * y ^ 3 + 2 * y := by
    field_simp
    ring
  nlinarith [mul_le_mul_of_nonneg_right upper (by positivity : (0 : ℝ) ≤ 4 * y ^ 2)]

end PhysicsMath.Mathematics
