module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The Fourier transform of an interval

Pure analysis; no physical assumption is used.

## Main results
- `integral_Icc_exp_mul_I`: `∫_{-α/2}^{α/2} e^{iτx} dx = α sinc(τα/2)`
-/

@[expose] public section

open Complex MeasureTheory Set
open scoped Real

namespace PhysicsMath.Mathematics

/-- **The Fourier transform of an interval** of length `α` is `α sinc(τα/2)`. -/
theorem integral_Icc_exp_mul_I {α : ℝ} (hα : 0 ≤ α) (τ : ℝ) :
    ∫ x in Icc (-(α / 2)) (α / 2), exp (τ * x * I) = (α * Real.sinc (τ * α / 2) : ℝ) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  rcases eq_or_ne τ 0 with rfl | hτ
  · simp
  rcases hα.eq_or_lt with rfl | hα0
  · simp
  have hτα : τ * α / 2 ≠ 0 := div_ne_zero (mul_ne_zero hτ hα0.ne') two_ne_zero
  have hI : (τ : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hτ) I_ne_zero
  have e : ∀ x : ℝ, exp (τ * x * I) = exp (τ * I * x) := fun x => by ring_nf
  simp only [e]
  rw [integral_exp_mul_complex hI, Real.sinc_of_ne_zero hτα]
  have h1 : exp (τ * I * ((α / 2 : ℝ) : ℂ)) = exp (((τ * α / 2 : ℝ) : ℂ) * I) := by
    push_cast
    ring_nf
  have h2 : exp (τ * I * ((-(α / 2) : ℝ) : ℂ)) = exp (-((τ * α / 2 : ℝ) : ℂ) * I) := by
    push_cast
    ring_nf
  have hs : exp (((τ * α / 2 : ℝ) : ℂ) * I) - exp (-((τ * α / 2 : ℝ) : ℂ) * I)
      = 2 * (Real.sin (τ * α / 2) : ℂ) * I := by
    rw [ofReal_sin, two_sin]
    linear_combination (exp (((τ * α / 2 : ℝ) : ℂ) * I)
      - exp (-((τ * α / 2 : ℝ) : ℂ) * I)) * I_sq
  have hτ' : (τ : ℂ) ≠ 0 := ofReal_ne_zero.2 hτ
  have hα' : (α : ℂ) ≠ 0 := ofReal_ne_zero.2 hα0.ne'
  rw [h1, h2, hs]
  generalize Real.sin (τ * α / 2) = y
  push_cast
  field_simp

end PhysicsMath.Mathematics
