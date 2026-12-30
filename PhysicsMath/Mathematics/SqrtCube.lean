module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The derivative of the cube of the square root

`y ↦ (√y)³` is differentiable on the whole real line, also at `0`, where `√` is not. Pure
analysis; no physical assumption is used.

## Main results
- `hasDerivAt_sqrt_pow_three`: the derivative is `(3/2) √y`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

/-- `((√y)³)' = (3/2) √y` for every real `y`. -/
theorem hasDerivAt_sqrt_pow_three (y : ℝ) :
    HasDerivAt (fun y => √y ^ 3) (3 / 2 * √y) y := by
  have h : ∀ y : ℝ, √y ^ 3 = y ^ (3 / 2 : ℝ) := by
    intro y
    rcases le_or_gt 0 y with hy | hy
    · rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hy]
      norm_num
    · have hc : Real.cos (3 / 2 * Real.pi) = 0 := by
        rw [show 3 / 2 * Real.pi = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
          Real.cos_pi_div_two, neg_zero]
      rw [Real.sqrt_eq_zero'.2 hy.le, Real.rpow_def_of_neg hy, hc, mul_zero,
        zero_pow three_ne_zero]
  simp only [h]
  refine (Real.hasDerivAt_rpow_const (p := 3 / 2) (Or.inr (by norm_num))).congr_deriv ?_
  rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]

end PhysicsMath.Mathematics
