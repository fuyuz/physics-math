module

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Polynomial.Bernstein
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# The first two moments of the binomial sum

`∑ i ≤ n, C(n, i) x^i = (1 + x)^n`, and the same sum with the factor `i` or `i²`: with
`p = x/(1 + x)` these are `n p (1 + x)^n` and `(n p + n (n - 1) p²) (1 + x)^n`. They follow from the
identities for Bernstein's polynomials. Pure algebra; no physical assumption is used.

## Main results
- `sum_choose_mul_pow`, `sum_val_mul_choose_mul_pow`, `sum_val_sq_mul_choose_mul_pow`
-/

@[expose] public section

open Polynomial Finset

namespace PhysicsMath.Mathematics

variable (n : ℕ) {x : ℝ}

theorem sum_choose_mul_pow (x : ℝ) :
    ∑ i : Fin (n + 1), (n.choose i : ℝ) * x ^ (i : ℕ) = (1 + x) ^ n := by
  rw [Fin.sum_univ_eq_sum_range fun i => (n.choose i : ℝ) * x ^ i, add_comm 1 x, add_pow]
  exact sum_congr rfl fun i _ => by rw [one_pow, mul_one, mul_comm]

/-- Bernstein's polynomial at `x/(1 + x)`, times `(1 + x)^n`. -/
private theorem eval_bernstein (hx : 1 + x ≠ 0) {i : ℕ} (hi : i ≤ n) :
    (bernsteinPolynomial ℝ n i).eval (x / (1 + x)) * (1 + x) ^ n = n.choose i * x ^ i := by
  have h1 : 1 - x / (1 + x) = (1 + x)⁻¹ := by
    field_simp
    ring
  have h2 : (1 + x) ^ n = (1 + x) ^ i * (1 + x) ^ (n - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi]
  simp only [bernsteinPolynomial, eval_mul, eval_natCast, eval_pow, eval_X, eval_sub, eval_one, h1]
  rw [h2, div_pow, inv_pow]
  field_simp

private theorem sum_mul_choose_eq (hx : 1 + x ≠ 0) (f : ℕ → ℝ) :
    ∑ i : Fin (n + 1), f i * ((n.choose i : ℝ) * x ^ (i : ℕ))
      = (∑ i ∈ range (n + 1), f i * (bernsteinPolynomial ℝ n i).eval (x / (1 + x)))
        * (1 + x) ^ n := by
  rw [Fin.sum_univ_eq_sum_range fun i => f i * ((n.choose i : ℝ) * x ^ i), sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_assoc, eval_bernstein n hx (Nat.lt_succ_iff.1 (mem_range.1 hi))]

private theorem sum_val_mul_eval (p : ℝ) :
    ∑ i ∈ range (n + 1), (i : ℝ) * (bernsteinPolynomial ℝ n i).eval p = n * p := by
  have h := congrArg (eval p) (bernsteinPolynomial.sum_smul ℝ n)
  simpa only [eval_finsetSum, nsmul_eq_mul, eval_mul, eval_natCast, eval_X] using h

theorem sum_val_mul_choose_mul_pow (hx : 1 + x ≠ 0) :
    ∑ i : Fin (n + 1), (i : ℝ) * ((n.choose i : ℝ) * x ^ (i : ℕ))
      = n * (x / (1 + x)) * (1 + x) ^ n := by
  rw [sum_mul_choose_eq n hx fun i => (i : ℝ), sum_val_mul_eval]

theorem sum_val_sq_mul_choose_mul_pow (hx : 1 + x ≠ 0) :
    ∑ i : Fin (n + 1), (i : ℝ) ^ 2 * ((n.choose i : ℝ) * x ^ (i : ℕ))
      = (n * (x / (1 + x)) + n * (n - 1) * (x / (1 + x)) ^ 2) * (1 + x) ^ n := by
  rw [sum_mul_choose_eq n hx fun i => (i : ℝ) ^ 2]
  congr 1
  set p := x / (1 + x)
  have h2 : ∑ i ∈ range (n + 1), ((i * (i - 1) : ℕ) : ℝ) * (bernsteinPolynomial ℝ n i).eval p
      = ((n * (n - 1) : ℕ) : ℝ) * p ^ 2 := by
    have h := congrArg (eval p) (bernsteinPolynomial.sum_mul_smul ℝ n)
    simpa only [eval_finsetSum, nsmul_eq_mul, eval_mul, eval_natCast, eval_pow, eval_X] using h
  have hcast : ∀ m : ℕ, ((m * (m - 1) : ℕ) : ℝ) = (m : ℝ) ^ 2 - m := fun m => by
    rcases m with _ | m
    · simp
    · push_cast [Nat.add_sub_cancel]
      ring
  simp only [hcast, sub_mul, sum_sub_distrib, sum_val_mul_eval] at h2
  linear_combination h2

end PhysicsMath.Mathematics
