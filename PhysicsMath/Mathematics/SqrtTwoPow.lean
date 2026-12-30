module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Powers of `√2`

## Main results
- `two_mul_inv_sqrt_two_pow`: `2 (1/√2)ⁿ = 2^{1 - n/2}`
-/

@[expose] public section

open Real

namespace PhysicsMath.Mathematics

/-- `2 (1/√2)ⁿ = 2^{1 - n/2}`. -/
theorem two_mul_inv_sqrt_two_pow (n : ℕ) : (2 : ℝ) * (√2)⁻¹ ^ n = 2 ^ (1 - (n : ℝ) / 2) := by
  rw [sqrt_eq_rpow, ← rpow_neg zero_le_two, ← rpow_mul_natCast zero_le_two, rpow_sub two_pos,
    rpow_one, div_eq_mul_inv (2 : ℝ) ((2 : ℝ) ^ ((n : ℝ) / 2)), ← rpow_neg zero_le_two]
  ring_nf

end PhysicsMath.Mathematics
