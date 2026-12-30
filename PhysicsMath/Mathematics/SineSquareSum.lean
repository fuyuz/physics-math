module

public import Mathlib.NumberTheory.ZetaValues

/-!
# The series `∑ sin²(πnx)/n²`

Pure analysis; no physical assumption is used.

## Main results
- `hasSum_sin_sq_div_sq`: `∑ sin²(πnx)/n² = π² x (1 - x)/2` for `0 ≤ x ≤ 1`
-/

@[expose] public section

open Real

namespace PhysicsMath.Mathematics

/-- `∑ sin²(πnx)/n² = π² x (1 - x)/2` for `0 ≤ x ≤ 1`. The term `n = 0` is zero. -/
theorem hasSum_sin_sq_div_sq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun n : ℕ => sin (π * n * x) ^ 2 / (n : ℝ) ^ 2) (π ^ 2 * x * (1 - x) / 2) := by
  have hcos := hasSum_one_div_nat_pow_mul_cos one_ne_zero hx
  have e : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval x
      = x ^ 2 - x + 1 / 6 := by
    have h : Polynomial.bernoulli 2 = Polynomial.X ^ 2 - Polynomial.X
        + Polynomial.C (1 / 6) := by
      rw [Polynomial.bernoulli_def]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bernoulli_zero,
        bernoulli_one, bernoulli_two, Nat.choose_zero_right, Nat.choose_self,
        Nat.choose_one_right, Nat.sub_zero, Nat.sub_self, Nat.add_one_sub_one]
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial]
      norm_num
      ring
    rw [mul_one, h]
    simp
  rw [e] at hcos
  have h := (hasSum_zeta_two.sub hcos).div_const 2
  have eterm : ∀ n : ℕ, (1 / (n : ℝ) ^ 2 - 1 / (n : ℝ) ^ (2 * 1) * cos (2 * π * n * x)) / 2
      = sin (π * n * x) ^ 2 / (n : ℝ) ^ 2 := fun n => by
    rw [show 2 * π * n * x = 2 * (π * n * x) by ring, cos_two_mul, cos_sq', mul_one]
    ring
  have esum : (π ^ 2 / 6 - (-1) ^ (1 + 1) * (2 * π) ^ (2 * 1) / 2 / ((2 * 1).factorial : ℝ)
      * (x ^ 2 - x + 1 / 6)) / 2 = π ^ 2 * x * (1 - x) / 2 := by
    simp only [mul_one, Nat.factorial_two]
    push_cast
    ring
  rw [esum] at h
  exact h.congr_fun fun n => (eterm n).symm

end PhysicsMath.Mathematics
