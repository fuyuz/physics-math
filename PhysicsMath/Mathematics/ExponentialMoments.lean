module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Factorial moments of the Poisson and geometric distributions

`∑ n (n-1) ⋯ (n-k+1) rⁿ/n! = r^k e^r`, which with the factor `e^{-r}` gives the factorial moments
of the Poisson distribution, and the first two moments of the geometric distribution. Pure
mathematics.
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

/-- The factorial moments of the Poisson distribution of parameter `r` are `r^k`. -/
theorem hasSum_poisson_descFactorial (r : ℝ) (k : ℕ) :
    HasSum (fun n : ℕ => (n.descFactorial k : ℝ) * (Real.exp (-r) * r ^ n / n.factorial))
      (r ^ k) := by
  have h := (hasSum_descFactorial_mul_pow_div_factorial r k).mul_left (Real.exp (-r))
  rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h
  exact h.congr_fun fun n => by ring

/-- The Poisson probabilities add up to one. -/
theorem hasSum_poisson (r : ℝ) :
    HasSum (fun n : ℕ => Real.exp (-r) * r ^ n / n.factorial) 1 := by
  simpa using hasSum_poisson_descFactorial r 0

/-- The mean of the Poisson distribution of parameter `r` is `r`. -/
theorem hasSum_poisson_mean (r : ℝ) :
    HasSum (fun n : ℕ => (n : ℝ) * (Real.exp (-r) * r ^ n / n.factorial)) r := by
  simpa using hasSum_poisson_descFactorial r 1

/-- The second factorial moment of the Poisson distribution is `r²`. -/
theorem hasSum_poisson_pair (r : ℝ) :
    HasSum (fun n : ℕ => (n : ℝ) * (n - 1) * (Real.exp (-r) * r ^ n / n.factorial)) (r ^ 2) := by
  simpa only [Nat.cast_descFactorial_two] using hasSum_poisson_descFactorial r 2

/-- Normalization, mean and second factorial moment of the geometric distribution. -/
theorem hasSum_geometric_descFactorial {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    HasSum (fun n : ℕ => (1 - x) * x ^ n) 1
      ∧ HasSum (fun n : ℕ => (n : ℝ) * ((1 - x) * x ^ n)) (x / (1 - x))
      ∧ HasSum (fun n : ℕ => (n : ℝ) * (n - 1) * ((1 - x) * x ^ n))
          (2 * (x / (1 - x)) ^ 2) := by
  have hx : ‖x‖ < 1 := by rwa [Real.norm_of_nonneg h0]
  have h : (1 - x) ≠ 0 := (sub_pos.mpr h1).ne'
  have hk : ∀ k : ℕ, HasSum (fun n : ℕ => ((n + k).choose k : ℝ) * x ^ n)
      (1 / (1 - x) ^ (k + 1)) := fun k => hasSum_choose_mul_geometric_of_norm_lt_one k hx
  have g0 := (hasSum_geometric_of_lt_one h0 h1).mul_left (1 - x)
  rw [mul_inv_cancel₀ h] at g0
  have g1 := hasSum_coe_mul_geometric_of_norm_lt_one hx
  have g2 := (hk 2).mul_left (2 * x ^ 2 * (1 - x))
  refine ⟨g0, ?_, ?_⟩
  · have e : (1 - x) * (x / (1 - x) ^ 2) = x / (1 - x) := by field_simp
    exact e ▸ (g1.mul_left (1 - x)).congr_fun fun n => by ring
  · have e : 2 * x ^ 2 * (1 - x) * (1 / (1 - x) ^ (2 + 1)) = 2 * (x / (1 - x)) ^ 2 := by
      field_simp
    rw [e] at g2
    refine (hasSum_nat_add_iff' 2).mp ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
      zero_mul, sub_self, mul_zero, add_zero, sub_zero]
    refine g2.congr_fun fun n => ?_
    rw [Nat.cast_choose_two]
    push_cast
    ring

end PhysicsMath.Mathematics
