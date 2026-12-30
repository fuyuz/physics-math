module

public import PhysicsMath.Mathematics.WidthInequality
public import PhysicsMath.Optics.Beams.ParaxialError

/-!
# No beam is better than a Gaussian beam

For a paraxial beam with the data `f` in the plane `z = 0` the second moment `∫ x² |A|² dx` is a
quadratic polynomial in `z` with leading coefficient `∫ |f'|²/k²`, and the width of `f` times the
width of its Fourier transform is at least one half. Hence waist times divergence, both as
standard deviations, is at least `1/(2k) = λ/(4π)`, with equality for Gaussian data.

## Physical assumptions
Those of `Paraxial.lean`, with one transverse dimension.

## Main results
- `integral_sq_mul_paraxialField`: **the second moment** as a polynomial in `z`
- `tendsto_width_div`: **the divergence** of the beam
- `waist_mul_divergence`: **waist × divergence `≥ λ/(4π)`**

Equality for Gaussian data is `sq_integral_normSq_eq_of_gaussian` with `exists_gaussian_width`.

## References
- H. Kogelnik, T. Li, *Laser Beams and Resonators*, Appl. Opt. 5, 1550 (1966)
-/

@[expose] public section

open Complex PhysicsMath.Mathematics MeasureTheory SchwartzMap FourierTransform Filter
  PhysicsMath.QuantumMechanics.Spectral PhysicsMath.QuantumMechanics.HarmonicOscillator
open scoped Real SchwartzMap Topology ComplexConjugate

namespace PhysicsMath.Optics.Beams

variable {k : ℝ}

/-- The power `∫ |A|² dx` of a paraxial beam does not depend on `z`. -/
theorem integral_normSq_paraxialField (hk : 0 < k) (f : 𝓢(ℝ, ℂ)) (y z : ℝ) :
    ∫ x, ‖paraxialField k f ![x, y, z]‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  simp only [paraxialField_eq_freeSchwartz hk]
  exact integral_norm_sq_freeSchwartz _ z f

/-- **The second moment of a paraxial beam** is a quadratic polynomial in `z`, with the leading
coefficient `∫ |f'|²/k²`: the spreading of a free wave packet, with `ħ t/m = z/k`. -/
theorem integral_sq_mul_paraxialField (hk : 0 < k) (f : 𝓢(ℝ, ℂ)) (y z : ℝ) :
    ∫ x, x ^ 2 * ‖paraxialField k f ![x, y, z]‖ ^ 2
      = (∫ x, x ^ 2 * ‖f x‖ ^ 2)
        + (z / k) * (∫ x, 2 * x * (conj (f x) * deriv f x).im)
        + (z / k) ^ 2 * ∫ x, ‖deriv f x‖ ^ 2 := by
  simp only [paraxialField_eq_freeSchwartz hk]
  rw [integral_sq_mul_freeSchwartz]
  simp only [one_mul]

/-- **The divergence**: the width of the beam grows like `z √(∫ |f'|²)/k`. -/
theorem tendsto_width_div (hk : 0 < k) (f : 𝓢(ℝ, ℂ)) (y : ℝ) :
    Tendsto (fun z : ℝ => (∫ x, x ^ 2 * ‖paraxialField k f ![x, y, z]‖ ^ 2) / z ^ 2) atTop
      (𝓝 ((∫ x, ‖deriv f x‖ ^ 2) / k ^ 2)) := by
  set a := ∫ x, x ^ 2 * ‖f x‖ ^ 2 with ha
  set b := ∫ x, 2 * x * (conj (f x) * deriv f x).im with hb
  set c := ∫ x, ‖deriv f x‖ ^ 2 with hc
  have h : Tendsto (fun z : ℝ => a * z⁻¹ ^ 2 + b / k * z⁻¹ + c / k ^ 2) atTop
      (𝓝 (a * 0 ^ 2 + b / k * 0 + c / k ^ 2)) :=
    (((tendsto_inv_atTop_zero.pow 2).const_mul a).add
      (tendsto_inv_atTop_zero.const_mul (b / k))).add_const _
  rw [zero_pow two_ne_zero, mul_zero, mul_zero, add_zero, zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  rw [integral_sq_mul_paraxialField hk, ← ha, ← hb, ← hc]
  have := hz.ne'
  have := hk.ne'
  field_simp

/-- **No beam is better than a Gaussian beam**: the variance of the position across the beam at
`z = 0` times the variance of the angle, the variance of the wave number over `k²`, is at least
`1/(4k²)`: waist times divergence is at least `λ/(4π)`. It holds for every centre `x₀` and every
mean wave number `κ₀`, hence for the standard deviations. -/
theorem waist_mul_divergence (hk : 0 < k) {f : 𝓢(ℝ, ℂ)} (hf : f ≠ 0) (x₀ κ₀ : ℝ) :
    1 / (4 * k ^ 2)
      ≤ ((∫ x, (x - x₀) ^ 2 * ‖f x‖ ^ 2) / ∫ x, ‖f x‖ ^ 2)
        * ((∫ x, ‖deriv f x - I * κ₀ * f x‖ ^ 2) / (k ^ 2 * ∫ x, ‖f x‖ ^ 2)) := by
  have hsq : ∀ u : 𝓢(ℝ, ℂ), Integrable fun x => ‖u x‖ ^ 2 := fun u =>
    (u.memLp 2 two_ne_zero volume).integrable_norm_pow two_ne_zero
  have h1 : Integrable fun x : ℝ => (x - x₀) ^ 2 * ‖f x‖ ^ 2 := by
    refine (hsq (positionOp f - (x₀ : ℂ) • f)).congr (ae_of_all _ fun x => ?_)
    simp only [_root_.sub_apply, _root_.smul_apply, positionOp_apply, smul_eq_mul]
    rw [← sub_mul, norm_mul, ← ofReal_sub, norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have h2 : Integrable fun x : ℝ => ‖deriv f x - I * κ₀ * f x‖ ^ 2 := by
    refine (hsq (derivCLM ℂ ℂ f - (I * κ₀) • f)).congr (ae_of_all _ fun x => ?_)
    simp only [_root_.sub_apply, _root_.smul_apply, derivCLM_apply, smul_eq_mul]
  have hN : 0 < ∫ x, ‖f x‖ ^ 2 := by
    obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
      by_contra h
      push Not at h
      exact hf (SchwartzMap.ext h)
    exact integral_pos_of_integrable_nonneg_ne_zero (f.continuous.norm.pow 2) (hsq f)
      (fun _ => sq_nonneg _) (pow_ne_zero 2 (norm_ne_zero_iff.2 hx))
  have h := sq_integral_normSq_le (f := f) (f' := deriv f) (x₀ := x₀) (κ₀ := κ₀)
    (fun x => f.differentiableAt.hasDerivAt) (hsq f) h1 h2
  set N := ∫ x, ‖f x‖ ^ 2
  set A := ∫ x, (x - x₀) ^ 2 * ‖f x‖ ^ 2
  set B := ∫ x, ‖deriv f x - I * κ₀ * f x‖ ^ 2
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg k)]

end PhysicsMath.Optics.Beams
