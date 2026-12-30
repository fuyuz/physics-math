module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import PhysicsMath.Mathematics.Laguerre

/-!
# Associated Laguerre polynomials with a real index

The polynomial `L` of degree `N` with `L(0) = 1` that solves Laguerre's equation
`x L'' + (α + 1 - x) L' + N L = 0` for a real `α > -1`: the associated Laguerre polynomial
`L_N^{(α)}` divided by its value at `0`. For a natural number `α` it is `laguerre N α` of
`Laguerre.lean`. Pure mathematics; no physical assumption is used.

## Main definitions
- `realLaguerre N α`: the polynomial, given by the recursion of its coefficients

## Main results
- `realLaguerre_equation`: Laguerre's differential equation
- `eval_zero_realLaguerre`, `eval_zero_derivative_realLaguerre`: the values at `0`
- `realLaguerre_natCast`: the agreement with `laguerre`

## References
- M. Abramowitz, I. A. Stegun, *Handbook of Mathematical Functions*, Ch. 22
-/

@[expose] public section

open Polynomial

namespace PhysicsMath.Mathematics

/-- The coefficients of the Laguerre polynomial with a real index:
`c₀ = 1`, `c_{j+1} = c_j (j - N)/((j + 1)(j + α + 1))`. -/
noncomputable def realLaguerreCoeff (N : ℕ) (α : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => realLaguerreCoeff N α j * ((j : ℝ) - N) / (((j : ℝ) + 1) * ((j : ℝ) + α + 1))

/-- The coefficients beyond the degree vanish. -/
theorem realLaguerreCoeff_eq_zero (N : ℕ) (α : ℝ) {j : ℕ} (h : N < j) :
    realLaguerreCoeff N α j = 0 := by
  induction j, Nat.succ_le_of_lt h using Nat.le_induction with
  | base => simp [realLaguerreCoeff]
  | succ j hj ih => rw [realLaguerreCoeff, ih (by omega), zero_mul, zero_div]

/-- The associated Laguerre polynomial of degree `N` and real index `α`, normalized to the value
`1` at `0`. It is meaningful for `α > -1`. -/
noncomputable def realLaguerre (N : ℕ) (α : ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range (N + 1), monomial j (realLaguerreCoeff N α j)

theorem coeff_realLaguerre (N : ℕ) (α : ℝ) (m : ℕ) :
    (realLaguerre N α).coeff m = realLaguerreCoeff N α m := by
  have h : (realLaguerre N α).coeff m
      = ∑ j ∈ Finset.range (N + 1), if j = m then realLaguerreCoeff N α j else 0 := by
    rw [realLaguerre, finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_monomial, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  rw [h, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (realLaguerreCoeff_eq_zero N α (by simpa using h)).symm

theorem eval_zero_realLaguerre (N : ℕ) (α : ℝ) : (realLaguerre N α).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_realLaguerre, realLaguerreCoeff]

/-- `L'(0) = -N/(α + 1)`. -/
theorem eval_zero_derivative_realLaguerre (N : ℕ) (α : ℝ) :
    (derivative (realLaguerre N α)).eval 0 = -N / (α + 1) := by
  rw [← coeff_zero_eq_eval_zero, coeff_derivative, coeff_realLaguerre]
  simp [realLaguerreCoeff]

/-- **Laguerre's equation** `x L'' + (α + 1 - x) L' + N L = 0` for `α > -1`. -/
theorem realLaguerre_equation (N : ℕ) {α : ℝ} (hα : -1 < α) :
    X * derivative (derivative (realLaguerre N α))
      + (C (α + 1) - X) * derivative (realLaguerre N α) + C (N : ℝ) * realLaguerre N α = 0 := by
  have hrec : ∀ m : ℕ, realLaguerreCoeff N α (m + 1) * (((m : ℝ) + 1) * ((m : ℝ) + α + 1))
      = realLaguerreCoeff N α m * ((m : ℝ) - N) := fun m => by
    have h1 : 0 < (m : ℝ) + α + 1 := by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    rw [realLaguerreCoeff, div_mul_cancel₀]
    positivity
  ext m
  rw [sub_mul, coeff_add, coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_zero]
  cases m with
  | zero =>
    simp only [coeff_X_mul_zero, coeff_derivative, coeff_realLaguerre]
    have h := hrec 0
    push_cast at h ⊢
    linear_combination h
  | succ m =>
    simp only [coeff_X_mul, coeff_derivative, coeff_realLaguerre]
    have h := hrec (m + 1)
    push_cast at h ⊢
    linear_combination h

/-- For a natural number as index this is the polynomial `laguerre`. -/
theorem realLaguerre_natCast (N α : ℕ) : realLaguerre N α = laguerre N α := by
  have h : ∀ j, realLaguerreCoeff N α j = laguerreCoeff N α j := fun j => by
    induction j with
    | zero => rw [realLaguerreCoeff, laguerreCoeff]
    | succ j ih => rw [realLaguerreCoeff, laguerreCoeff, ih]
  ext m
  rw [coeff_realLaguerre, coeff_laguerre, h]

end PhysicsMath.Mathematics
