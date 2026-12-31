module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import PhysicsMath.Mathematics.BesselOne
public import PhysicsMath.Mathematics.BesselZero

/-!
# Bessel's integrals of integer order

`B n x = (1/2π) ∫₀^{2π} cos (nθ - x sin θ) dθ`, Bessel's integral of order `n ∈ ℤ`. For `n = 0, 1`
these are `besselIntegral` and `besselOne`. As there, they are not identified with the power
series of Mathlib. Pure analysis; no physical assumption is used.

## Main results
- `besselFourier_neg_right`: `B n (-x) = (-1)ⁿ B n x`
- `integral_exp_I_mul_add_sin`: `∫₀^{2π} e^{i(nθ + x sin θ)} dθ = 2π B n (-x)`
-/

@[expose] public section

open Real intervalIntegral

namespace PhysicsMath.Mathematics

/-- **Bessel's integral** of the integer order `n`. -/
noncomputable def besselFourier (n : ℤ) (x : ℝ) : ℝ :=
  (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, cos (n * θ - x * sin θ)

theorem besselFourier_zero_left (x : ℝ) : besselFourier 0 x = besselIntegral x := by
  simp only [besselFourier, besselIntegral, Int.cast_zero, zero_mul, zero_sub, cos_neg]

theorem besselFourier_one (x : ℝ) : besselFourier 1 x = besselOne x := by
  simp only [besselFourier, besselOne, Int.cast_one, one_mul]

private theorem periodic_cos_int_mul (n : ℤ) (x : ℝ) :
    Function.Periodic (fun θ => cos (n * θ - x * sin θ)) (2 * π) := fun θ => by
  simp only [sin_add_two_pi]
  rw [mul_add, add_sub_right_comm, cos_add_int_mul_two_pi]

theorem besselFourier_neg_right (n : ℤ) (x : ℝ) :
    besselFourier n (-x) = (-1) ^ n * besselFourier n x := by
  rw [besselFourier, besselFourier, mul_left_comm ((-1 : ℝ) ^ n)]
  congr 1
  have h1 : ∫ θ in (0 : ℝ)..2 * π, cos (n * θ - -x * sin θ)
      = ∫ θ in (0 : ℝ)..2 * π, cos (n * (θ + π) - -x * sin (θ + π)) := by
    rw [integral_comp_add_right (fun θ => cos (n * θ - -x * sin θ)), zero_add]
    have h := (periodic_cos_int_mul n (-x)).intervalIntegral_add_eq 0 π
    rwa [zero_add, add_comm π] at h
  rw [h1, ← intervalIntegral.integral_const_mul]
  refine integral_congr fun θ _ => ?_
  simp only [sin_add_pi, neg_mul_neg]
  rw [show (n : ℝ) * (θ + π) - x * sin θ = (n * θ - x * sin θ) + n * π by ring,
    cos_add_int_mul_pi]

/-- The complex form of Bessel's integral. -/
theorem integral_exp_I_mul_add_sin (n : ℤ) (x : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, Complex.exp (Complex.I * (n * θ + x * sin θ : ℝ))
      = (2 * π * besselFourier n (-x) : ℝ) := by
  have e : ∀ θ : ℝ, Complex.exp (Complex.I * (n * θ + x * sin θ : ℝ))
      = (cos (n * θ + x * sin θ) : ℂ) + (sin (n * θ + x * sin θ) : ℂ) * Complex.I := fun θ => by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hper : Function.Periodic (fun θ => sin (n * θ + x * sin θ)) (2 * π) := fun θ => by
    simp only [sin_add_two_pi]
    rw [mul_add, add_right_comm, sin_add_int_mul_two_pi]
  have hsin : ∫ θ in (0 : ℝ)..2 * π, sin (n * θ + x * sin θ) = 0 := by
    have h := integral_comp_sub_left (a := 0) (b := 2 * π)
      (fun θ => sin (n * θ + x * sin θ)) (2 * π)
    have h2 : ∀ θ : ℝ, sin (n * (2 * π - θ) + x * sin (2 * π - θ))
        = -sin (n * θ + x * sin θ) := fun θ => by
      rw [sin_two_pi_sub, ← sin_neg (n * θ + x * sin θ),
        show (n : ℝ) * (2 * π - θ) + x * -sin θ = -(n * θ + x * sin θ) + n * (2 * π) by ring,
        sin_add_int_mul_two_pi]
    simp only [h2, intervalIntegral.integral_neg, sub_zero, sub_self] at h
    linarith
  have hcos : ∫ θ in (0 : ℝ)..2 * π, cos (n * θ + x * sin θ) = 2 * π * besselFourier n (-x) := by
    rw [besselFourier, mul_inv_cancel_left₀ two_pi_pos.ne']
    simp only [neg_mul, sub_neg_eq_add]
  simp only [e]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun θ : ℝ =>
      (cos (n * θ + x * sin θ) : ℂ)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun θ : ℝ =>
      (sin (n * θ + x * sin θ) : ℂ) * Complex.I).intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, hsin, hcos, Complex.ofReal_zero, zero_mul, add_zero]

end PhysicsMath.Mathematics
