module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Bessel's integral of order zero and its first zero

`J₀ K = (1/2π) ∫₀^{2π} cos (K sin θ) dθ`, Bessel's integral. Mathlib defines the Bessel functions
by their power series and does not yet have the integral representation; the two are not
identified here. Pure analysis; no physical assumption is used.

## Main definitions
- `besselIntegral K`: `J₀ K`

## Main results
- `integral_exp_I_mul_sin`: `∫₀^{2π} e^{iK sin θ} dθ = 2π J₀ K`
- `integral_cos_sub_mul_sin`: `∫₀^{2π} cos (k - K sin θ) dθ = 2π J₀ K cos k`
- `besselIntegral_two_pos`, `besselIntegral_three_neg`, `exists_besselIntegral_eq_zero`:
  `J₀` has a zero between `2` and `3`
-/

@[expose] public section

open Real intervalIntegral Set
open scoped Nat

namespace PhysicsMath.Mathematics

/-- **Bessel's integral** `J₀ K = (1/2π) ∫₀^{2π} cos (K sin θ) dθ`. -/
noncomputable def besselIntegral (K : ℝ) : ℝ :=
  (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, cos (K * sin θ)

private theorem integral_cos_mul_sin (K : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, cos (K * sin θ) = 2 * π * besselIntegral K := by
  rw [besselIntegral, mul_inv_cancel_left₀ two_pi_pos.ne']

/-- `J₀ 0 = 1`. -/
theorem besselIntegral_zero : besselIntegral 0 = 1 := by
  rw [besselIntegral]
  simp only [zero_mul, cos_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  exact inv_mul_cancel₀ two_pi_pos.ne'

/-- `J₀` is even. -/
theorem besselIntegral_neg (K : ℝ) : besselIntegral (-K) = besselIntegral K := by
  simp only [besselIntegral, neg_mul, cos_neg]

/-- `J₀` is continuous. -/
theorem continuous_besselIntegral : Continuous besselIntegral :=
  continuous_const.mul (continuous_parametric_intervalIntegral_of_continuous'
    (f := fun K θ => cos (K * sin θ)) (by fun_prop) 0 (2 * π))

/-- The odd part averages to zero. -/
theorem integral_sin_const_mul_sin (K : ℝ) : ∫ θ in (0 : ℝ)..2 * π, sin (K * sin θ) = 0 := by
  have h := integral_comp_sub_left (a := 0) (b := 2 * π) (fun θ => sin (K * sin θ)) (2 * π)
  simp only [sin_two_pi_sub, mul_neg, sin_neg, intervalIntegral.integral_neg, sub_zero,
    sub_self] at h
  linarith

/-- `∫₀^{2π} e^{iK sin θ} dθ = 2π J₀ K`. -/
theorem integral_exp_I_mul_sin (K : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, Complex.exp (Complex.I * (K * sin θ : ℝ))
      = (2 * π * besselIntegral K : ℝ) := by
  have e : ∀ θ : ℝ, Complex.exp (Complex.I * (K * sin θ : ℝ))
      = (cos (K * sin θ) : ℂ) + (sin (K * sin θ) : ℂ) * Complex.I := fun θ => by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [e]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun θ : ℝ =>
      (cos (K * sin θ) : ℂ)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun θ : ℝ =>
      (sin (K * sin θ) : ℂ) * Complex.I).intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, integral_sin_const_mul_sin, Complex.ofReal_zero, zero_mul,
    add_zero, integral_cos_mul_sin]

/-- `∫₀^{2π} cos (k - K sin θ) dθ = 2π J₀ K cos k`. -/
theorem integral_cos_sub_mul_sin (k K : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, cos (k - K * sin θ) = 2 * π * besselIntegral K * cos k := by
  simp only [cos_sub]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun θ : ℝ =>
      cos k * cos (K * sin θ)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun θ : ℝ =>
      sin k * sin (K * sin θ)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin_const_mul_sin, mul_zero, add_zero, integral_cos_mul_sin, mul_comm]

/-! ### The first zero -/

private theorem integral_sin_pow_add_two (n : ℕ) :
    ∫ θ in (0 : ℝ)..2 * π, sin θ ^ (n + 2)
      = (n + 1) / (n + 2) * ∫ θ in (0 : ℝ)..2 * π, sin θ ^ n := by
  rw [integral_sin_pow]
  simp

private theorem integral_sin_pows :
    (∫ θ in (0 : ℝ)..2 * π, sin θ ^ 2) = π
    ∧ (∫ θ in (0 : ℝ)..2 * π, sin θ ^ 4) = 3 * π / 4
    ∧ (∫ θ in (0 : ℝ)..2 * π, sin θ ^ 6) = 5 * π / 8
    ∧ (∫ θ in (0 : ℝ)..2 * π, sin θ ^ 8) = 35 * π / 64 := by
  have h0 : ∫ θ in (0 : ℝ)..2 * π, sin θ ^ 0 = 2 * π := by simp
  have h2 : ∫ θ in (0 : ℝ)..2 * π, sin θ ^ 2 = π := by
    rw [integral_sin_pow_add_two 0, h0]
    push_cast
    ring
  have h4 : ∫ θ in (0 : ℝ)..2 * π, sin θ ^ 4 = 3 * π / 4 := by
    rw [integral_sin_pow_add_two 2, h2]
    push_cast
    ring
  have h6 : ∫ θ in (0 : ℝ)..2 * π, sin θ ^ 6 = 5 * π / 8 := by
    rw [integral_sin_pow_add_two 4, h4]
    push_cast
    ring
  have h8 : ∫ θ in (0 : ℝ)..2 * π, sin θ ^ 8 = 35 * π / 64 := by
    rw [integral_sin_pow_add_two 6, h6]
    push_cast
    ring
  exact ⟨h2, h4, h6, h8⟩

private theorem taylor_six_le_cos (x : ℝ) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ cos x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have h := sum_lt_cos hx (n := 4) (by decide) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private theorem cos_le_taylor_eight (x : ℝ) :
    cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have h := cos_le_sum x (n := 5) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private theorem integral_even_polynomial (a b c d e : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π,
        (a + b * sin θ ^ 2 + c * sin θ ^ 4 + d * sin θ ^ 6 + e * sin θ ^ 8)
      = π * (2 * a + b + 3 / 4 * c + 5 / 8 * d + 35 / 64 * e) := by
  obtain ⟨h2, h4, h6, h8⟩ := integral_sin_pows
  rw [integral_add, integral_add, integral_add, integral_add, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h2, h4, h6, h8,
    smul_eq_mul]
  · ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- `J₀ 2 > 0` (its value is `0.2239…`). -/
theorem besselIntegral_two_pos : 0 < besselIntegral 2 := by
  refine mul_pos (inv_pos.2 two_pi_pos) ?_
  have h : ∫ θ in (0 : ℝ)..2 * π,
        (1 + (-2) * sin θ ^ 2 + 2 / 3 * sin θ ^ 4 + (-(4 / 45)) * sin θ ^ 6 + 0 * sin θ ^ 8)
      ≤ ∫ θ in (0 : ℝ)..2 * π, cos (2 * sin θ) := by
    refine integral_mono_on two_pi_pos.le (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun θ _ => ?_
    exact le_of_eq_of_le (by ring) (taylor_six_le_cos (2 * sin θ))
  rw [integral_even_polynomial] at h
  refine lt_of_lt_of_le (mul_pos pi_pos ?_) h
  norm_num

/-- `J₀ 3 < 0` (its value is `-0.2601…`). -/
theorem besselIntegral_three_neg : besselIntegral 3 < 0 := by
  refine mul_neg_of_pos_of_neg (inv_pos.2 two_pi_pos) ?_
  have h : ∫ θ in (0 : ℝ)..2 * π, cos (3 * sin θ)
      ≤ ∫ θ in (0 : ℝ)..2 * π, (1 + (-(9 / 2)) * sin θ ^ 2 + 27 / 8 * sin θ ^ 4
          + (-(81 / 80)) * sin θ ^ 6 + 729 / 4480 * sin θ ^ 8) := by
    refine integral_mono_on two_pi_pos.le (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun θ _ => ?_
    exact (cos_le_taylor_eight (3 * sin θ)).trans_eq (by ring)
  rw [integral_even_polynomial] at h
  refine lt_of_le_of_lt h (mul_neg_of_pos_of_neg pi_pos ?_)
  norm_num

/-- **`J₀` has a zero between `2` and `3`** (it is `2.4048…`). -/
theorem exists_besselIntegral_eq_zero : ∃ K ∈ Ioo (2 : ℝ) 3, besselIntegral K = 0 :=
  intermediate_value_Ioo' (by norm_num) continuous_besselIntegral.continuousOn
    ⟨besselIntegral_three_neg, besselIntegral_two_pos⟩

end PhysicsMath.Mathematics
