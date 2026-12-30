module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The first two moments of the Poisson series

`∑ xⁿ/n! = eˣ`, `∑ n xⁿ/n! = x eˣ`, `∑ n² xⁿ/n! = (x² + x) eˣ`. Pure analysis; no physical
assumption is used.

## Main results
- `hasSum_pow_div_factorial`, `hasSum_mul_pow_div_factorial`, `hasSum_sq_mul_pow_div_factorial`
-/

@[expose] public section

open Real
open scoped Nat

namespace PhysicsMath.Mathematics

theorem hasSum_pow_div_factorial (x : ℝ) : HasSum (fun n : ℕ => x ^ n / n !) (exp x) := by
  rw [exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private theorem succ_mul_term (x : ℝ) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * (x ^ (n + 1) / (n + 1)!) = x * (x ^ n / n !) := by
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

theorem hasSum_mul_pow_div_factorial (x : ℝ) :
    HasSum (fun n : ℕ => (n : ℝ) * (x ^ n / n !)) (x * exp x) := by
  refine (hasSum_nat_add_iff' 1).1 ?_
  simp only [succ_mul_term, Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  exact (hasSum_pow_div_factorial x).mul_left x

theorem hasSum_sq_mul_pow_div_factorial (x : ℝ) :
    HasSum (fun n : ℕ => (n : ℝ) ^ 2 * (x ^ n / n !)) ((x ^ 2 + x) * exp x) := by
  refine (hasSum_nat_add_iff' 1).1 ?_
  have h : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * (x ^ (n + 1) / (n + 1)!)
      = x * ((n : ℝ) * (x ^ n / n !) + x ^ n / n !) := fun n => by
    rw [sq, mul_assoc, succ_mul_term]
    push_cast
    ring
  simp only [h, Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_mul, sub_zero]
  rw [show (x ^ 2 + x) * exp x = x * (x * exp x + exp x) by ring]
  exact ((hasSum_mul_pow_div_factorial x).add (hasSum_pow_div_factorial x)).mul_left x

end PhysicsMath.Mathematics
