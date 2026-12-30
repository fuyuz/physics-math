module

public import PhysicsMath.Mathematics.ExponentialMoments

/-!
# The first two moments of the exponential series

`∑ n xⁿ/n! = x eˣ` and `∑ n² xⁿ/n! = (x² + x) eˣ`, from the factorial moments of
`ExponentialMoments.lean`. Pure analysis; no physical assumption is used.

## Main results
- `hasSum_mul_pow_div_factorial`, `hasSum_sq_mul_pow_div_factorial`
-/

@[expose] public section

open Real
open scoped Nat

namespace PhysicsMath.Mathematics

theorem hasSum_mul_pow_div_factorial (x : ℝ) :
    HasSum (fun n : ℕ => (n : ℝ) * (x ^ n / n !)) (x * exp x) := by
  simpa using hasSum_descFactorial_mul_pow_div_factorial x 1

theorem hasSum_sq_mul_pow_div_factorial (x : ℝ) :
    HasSum (fun n : ℕ => (n : ℝ) ^ 2 * (x ^ n / n !)) ((x ^ 2 + x) * exp x) := by
  have h := (hasSum_descFactorial_mul_pow_div_factorial x 2).add (hasSum_mul_pow_div_factorial x)
  rw [← add_mul] at h
  refine h.congr_fun fun n => ?_
  rw [Nat.cast_descFactorial_two]
  ring

end PhysicsMath.Mathematics
