module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import PhysicsMath.Mathematics.RadialLaplacian

/-!
# Associated Laguerre polynomials and decaying radial profiles

The polynomial `M` of degree `N` with `M(0) = 1` that solves Laguerre's equation
`x M'' + (α + 1 - x) M' + N M = 0`. It is the associated Laguerre polynomial `L_N^{(α)}` divided by
its value at `0`. Also: a polynomial times `e^{-β r}` is a decaying profile in the sense of
`RadialLaplacian.lean`. Pure mathematics; no physical assumption is used.

## Main definitions
- `laguerre N α`: the polynomial, given by the recursion of its coefficients

## Main results
- `laguerre_equation`: Laguerre's differential equation
- `natDegree_laguerre`: the degree is `N`
- `exists_isDecayingProfile_polynomial_mul_exp`

## References
- M. Abramowitz, I. A. Stegun, *Handbook of Mathematical Functions*, Ch. 22
-/

@[expose] public section

open Polynomial

namespace PhysicsMath.Mathematics

/-- The coefficients of the Laguerre polynomial:
`c₀ = 1`, `c_{j+1} = c_j (j - N)/((j + 1)(j + α + 1))`. -/
noncomputable def laguerreCoeff (N α : ℕ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => laguerreCoeff N α j * ((j : ℝ) - N) / (((j : ℝ) + 1) * ((j : ℝ) + α + 1))

/-- The coefficients beyond the degree vanish. -/
theorem laguerreCoeff_eq_zero (N α : ℕ) {j : ℕ} (h : N < j) : laguerreCoeff N α j = 0 := by
  induction j, Nat.succ_le_of_lt h using Nat.le_induction with
  | base => simp [laguerreCoeff]
  | succ j hj ih => rw [laguerreCoeff, ih (by omega), zero_mul, zero_div]

/-- The coefficients up to the degree do not vanish. -/
theorem laguerreCoeff_ne_zero (N α : ℕ) {j : ℕ} (h : j ≤ N) : laguerreCoeff N α j ≠ 0 := by
  induction j with
  | zero => simp [laguerreCoeff]
  | succ j ih =>
    have h1 : (j : ℝ) - N ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast (Nat.lt_of_succ_le h).ne)
    rw [laguerreCoeff]
    exact div_ne_zero (mul_ne_zero (ih (Nat.le_of_succ_le h)) h1) (by positivity)

/-- The associated Laguerre polynomial of degree `N` and index `α`, normalized to the value `1`
at `0`. -/
noncomputable def laguerre (N α : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (N + 1), monomial j (laguerreCoeff N α j)

theorem coeff_laguerre (N α m : ℕ) : (laguerre N α).coeff m = laguerreCoeff N α m := by
  have h : (laguerre N α).coeff m
      = ∑ j ∈ Finset.range (N + 1), if j = m then laguerreCoeff N α j else 0 := by
    rw [laguerre, finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_monomial, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  rw [h, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (laguerreCoeff_eq_zero N α (by simpa using h)).symm

theorem eval_zero_laguerre (N α : ℕ) : (laguerre N α).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_laguerre, laguerreCoeff]

theorem natDegree_laguerre (N α : ℕ) : (laguerre N α).natDegree = N := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [coeff_laguerre, laguerreCoeff_eq_zero N α hm]
  · rw [coeff_laguerre]
    exact laguerreCoeff_ne_zero N α le_rfl

/-- **Laguerre's equation** `x M'' + (α + 1 - x) M' + N M = 0`. -/
theorem laguerre_equation (N α : ℕ) :
    X * derivative (derivative (laguerre N α))
      + (C ((α : ℝ) + 1) - X) * derivative (laguerre N α) + C (N : ℝ) * laguerre N α = 0 := by
  have hrec : ∀ m : ℕ, laguerreCoeff N α (m + 1) * (((m : ℝ) + 1) * ((m : ℝ) + α + 1))
      = laguerreCoeff N α m * ((m : ℝ) - N) := fun m => by
    rw [laguerreCoeff, div_mul_cancel₀]
    positivity
  ext m
  rw [sub_mul, coeff_add, coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_zero]
  cases m with
  | zero =>
    simp only [coeff_X_mul_zero, coeff_derivative, coeff_laguerre]
    have h := hrec 0
    push_cast at h ⊢
    linear_combination h
  | succ m =>
    simp only [coeff_X_mul, coeff_derivative, coeff_laguerre]
    have h := hrec (m + 1)
    push_cast at h ⊢
    linear_combination h

/-- A polynomial times `e^{-β r}` is bounded by a multiple of `e^{-β r/2}` on `[0, ∞)`. -/
theorem exists_abs_eval_mul_exp_le (q : ℝ[X]) {β : ℝ} (hβ : 0 < β) :
    ∃ C, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r →
      |q.eval r * Real.exp (-β * r)| ≤ C * Real.exp (-(β / 2) * r) := by
  have hβ2 : 0 < β / 2 := half_pos hβ
  choose M hM using fun n => exists_pow_mul_exp_le hβ2 n
  have hM0 : ∀ n, 0 ≤ M n := fun n =>
    le_trans (by positivity) (hM n 0 le_rfl)
  refine ⟨∑ n ∈ Finset.range (q.natDegree + 1), |q.coeff n| * M n,
    Finset.sum_nonneg fun n _ => mul_nonneg (abs_nonneg _) (hM0 n), fun r hr => ?_⟩
  have e : Real.exp (-β * r) = Real.exp (-(β / 2) * r) * Real.exp (-(β / 2) * r) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [abs_mul, abs_of_pos (Real.exp_pos _), e, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [eval_eq_sum_range]
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [abs_mul, abs_of_nonneg (pow_nonneg hr n), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hM n r hr) (abs_nonneg _)

private theorem hasDerivAt_eval_mul_exp (q : ℝ[X]) (β r : ℝ) :
    HasDerivAt (fun r => q.eval r * Real.exp (-β * r))
      ((derivative q - C β * q).eval r * Real.exp (-β * r)) r := by
  have h := (q.hasDerivAt r).mul ((hasDerivAt_id r).const_mul (-β)).exp
  refine h.congr_deriv ?_
  simp only [id, eval_sub, eval_mul, eval_C]
  ring

/-- **A polynomial times `e^{-β r}`** is a decaying profile, with the derivatives
`(q' - β q) e^{-β r}` and `(q'' - 2β q' + β² q) e^{-β r}`. -/
theorem exists_isDecayingProfile_polynomial_mul_exp (q : ℝ[X]) {β : ℝ} (hβ : 0 < β) :
    ∃ A, IsDecayingProfile (fun r => q.eval r * Real.exp (-β * r))
      (fun r => (derivative q - C β * q).eval r * Real.exp (-β * r))
      (fun r => (derivative (derivative q - C β * q) - C β * (derivative q - C β * q)).eval r
        * Real.exp (-β * r)) A (β / 2) := by
  obtain ⟨A, hA0, hA⟩ := exists_abs_eval_mul_exp_le q hβ
  obtain ⟨B, hB0, hB⟩ := exists_abs_eval_mul_exp_le (derivative q - C β * q) hβ
  obtain ⟨D, hD0, hD⟩ := exists_abs_eval_mul_exp_le
    (derivative (derivative q - C β * q) - C β * (derivative q - C β * q)) hβ
  have hle : ∀ (c : ℝ) (r : ℝ), c ≤ A + B + D →
      c * Real.exp (-(β / 2) * r) ≤ (A + B + D) * Real.exp (-(β / 2) * r) := fun c r h =>
    mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
  refine ⟨A + B + D, half_pos hβ, hasDerivAt_eval_mul_exp q β, hasDerivAt_eval_mul_exp _ β,
    (Polynomial.continuous _).mul (by fun_prop), fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · exact (hA r hr).trans (hle A r (by linarith))
  · exact (hB r hr).trans (hle B r (by linarith))
  · exact (hD r hr).trans (hle D r (by linarith))

end PhysicsMath.Mathematics
