module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Factorial moments of the exponential series

`∑ n (n-1) ⋯ (n-k+1) rⁿ/n! = r^k e^r`. With the factor `e^{-r}` these are the factorial moments of
the Poisson distribution. Pure mathematics.
-/

@[expose] public section

namespace PhysicsMath.Mathematics

/-- The exponential series `∑ rⁿ/n! = e^r`. -/
theorem hasSum_pow_div_factorial (r : ℝ) :
    HasSum (fun n : ℕ => r ^ n / n.factorial) (Real.exp r) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp r

/-- **Factorial moments**: `∑ n (n-1) ⋯ (n-k+1) rⁿ/n! = r^k e^r`. -/
theorem hasSum_descFactorial_mul_pow_div_factorial (r : ℝ) (k : ℕ) :
    HasSum (fun n : ℕ => (n.descFactorial k : ℝ) * (r ^ n / n.factorial))
      (r ^ k * Real.exp r) := by
  have hlow : ∑ i ∈ Finset.range k, (i.descFactorial k : ℝ) * (r ^ i / i.factorial) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [Nat.descFactorial_of_lt (Finset.mem_range.mp hi), Nat.cast_zero, zero_mul]
  rw [← hasSum_nat_add_iff' k, hlow, sub_zero]
  refine ((hasSum_pow_div_factorial r).mul_left (r ^ k)).congr_fun fun n => ?_
  have h : (n.factorial : ℝ) * ((n + k).descFactorial k : ℝ) = (n + k).factorial := by
    have := Nat.factorial_mul_descFactorial (Nat.le_add_left k n)
    rw [Nat.add_sub_cancel] at this
    exact_mod_cast this
  have h1 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have h2 : ((n + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n + k).factorial_ne_zero
  rw [pow_add]
  field_simp
  linear_combination (r ^ n * r ^ k) * h

end PhysicsMath.Mathematics
