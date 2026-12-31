module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import PhysicsMath.Mathematics.FourierLpTwo
public import PhysicsMath.Mathematics.GaussianSchwartz

/-!
# The Fourier integrals of `e^{-cy²}` and `y² e^{-cy²}`

Pure analysis; no physical assumption is used.

## Main results
- `integral_gaussian_mul_cexp`: `∫ e^{-cy²} e^{ity} dy = √(π/c) e^{-t²/(4c)}`
- `integral_sq_mul_gaussian_mul_cexp`: `∫ y² e^{-cy²} e^{ity} dy` is `(2c - t²)/(4c²)` times that
-/

@[expose] public section

open MeasureTheory SchwartzMap FourierTransform Polynomial
open scoped SchwartzMap Real

namespace PhysicsMath.Mathematics

variable {c : ℝ}

/-- The Fourier integral of a Gaussian. -/
theorem integral_gaussian_mul_cexp (hc : 0 < c) (t : ℝ) :
    ∫ y : ℝ, Complex.exp (-c * y ^ 2) * Complex.exp ((t * y : ℝ) * Complex.I)
      = (Real.sqrt (π / c) * Real.exp (-t ^ 2 / (4 * c)) : ℝ) := by
  have h := fourierIntegral_gaussian (b := (c : ℂ)) (by simpa using hc) (t : ℂ)
  have e : ((π : ℂ) / c) ^ (1 / 2 : ℂ) = (Real.sqrt (π / c) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    rw [Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [e] at h
  push_cast
  rw [← h]
  congr 1
  funext y
  rw [mul_comm]
  congr 2
  ring

/-- The Fourier integral of `y² e^{-cy²}`. -/
theorem integral_sq_mul_gaussian_mul_cexp (hc : 0 < c) (t : ℝ) :
    ∫ y : ℝ, (y : ℂ) ^ 2 * Complex.exp (-c * y ^ 2) * Complex.exp ((t * y : ℝ) * Complex.I)
      = (((2 * c - t ^ 2) / (4 * c ^ 2) : ℝ) : ℂ)
        * ∫ y : ℝ, Complex.exp (-c * y ^ 2) * Complex.exp ((t * y : ℝ) * Complex.I) := by
  set g := polyGaussian hc 1 with hg
  have hF : ∀ f : 𝓢(ℝ, ℂ), (𝓕 f : 𝓢(ℝ, ℂ)) (-t / (2 * π))
      = ∫ y : ℝ, f y * Complex.exp ((t * y : ℝ) * Complex.I) := by
    intro f
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
    congr 1
    funext y
    rw [smul_eq_mul, mul_comm]
    congr 3
    have := Real.pi_ne_zero
    field_simp
  have hd : ∀ P : ℂ[X], derivCLM ℂ ℂ (polyGaussian hc P)
      = polyGaussian hc (gaussianDerivPoly c P) := by
    intro P
    ext y
    rw [derivCLM_apply]
    exact (hasDerivAt_polyGaussianFun c P y).deriv
  have h2 : (𝓕 (derivCLM ℂ ℂ (derivCLM ℂ ℂ g)) : 𝓢(ℝ, ℂ)) (-t / (2 * π))
      = -(t : ℂ) ^ 2 * (𝓕 g : 𝓢(ℝ, ℂ)) (-t / (2 * π)) := by
    rw [fourier_derivCLM_apply, fourier_derivCLM_apply, ← mul_assoc]
    have h1 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have e : (2 * (π : ℂ) * Complex.I * ((-t / (2 * π) : ℝ) : ℂ)) = -(t : ℂ) * Complex.I := by
      push_cast
      field_simp
    rw [e]
    linear_combination ((t : ℂ) ^ 2 * (𝓕 g : 𝓢(ℝ, ℂ)) (-t / (2 * π))) * Complex.I_sq
  have hX : ∀ y : ℝ, (y : ℂ) ^ 2 * Complex.exp (-c * y ^ 2)
      = (4 * (c : ℂ) ^ 2)⁻¹ * (derivCLM ℂ ℂ (derivCLM ℂ ℂ g) y + 2 * c * g y) := by
    intro y
    have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    rw [hg, hd, hd, polyGaussian_apply, polyGaussian_apply]
    simp only [gaussianDerivPoly, derivative_one, zero_sub, mul_one, derivative_neg,
      derivative_mul, derivative_C, derivative_X, zero_mul, zero_add, eval_sub, eval_neg,
      eval_mul, eval_C, eval_X, eval_one]
    field_simp
    ring
  have hi : ∀ f : 𝓢(ℝ, ℂ),
      Integrable fun y : ℝ => f y * Complex.exp ((t * y : ℝ) * Complex.I) := by
    intro f
    refine f.integrable.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun y => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have h0 : ∫ y : ℝ, Complex.exp (-c * y ^ 2) * Complex.exp ((t * y : ℝ) * Complex.I)
      = (𝓕 g : 𝓢(ℝ, ℂ)) (-t / (2 * π)) := by
    rw [hF, hg]
    congr 1
    funext y
    rw [polyGaussian_apply, eval_one, one_mul]
  have e : ∀ y : ℝ, (y : ℂ) ^ 2 * Complex.exp (-c * y ^ 2)
        * Complex.exp ((t * y : ℝ) * Complex.I)
      = (4 * (c : ℂ) ^ 2)⁻¹ * (derivCLM ℂ ℂ (derivCLM ℂ ℂ g) y
          * Complex.exp ((t * y : ℝ) * Complex.I)
        + 2 * c * (g y * Complex.exp ((t * y : ℝ) * Complex.I))) := by
    intro y
    rw [hX]
    ring
  simp only [e]
  rw [integral_const_mul, integral_add (hi _) ((hi g).const_mul _), integral_const_mul, ← hF,
    ← hF, h2, h0]
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  push_cast
  field_simp
  ring

end PhysicsMath.Mathematics
