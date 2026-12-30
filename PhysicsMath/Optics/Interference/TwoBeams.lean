module

public import PhysicsMath.Optics.Diffraction.PointSources
public import PhysicsMath.Optics.Interfaces.Energy

/-!
# Interference of two beams; Young's experiment

The intensity of a monochromatic field is the average over a period of the square of the real
field. Two fields interfere: `I = I₁ + I₂ + 2 √(I₁ I₂) cos δ`. Two coherent point sources give
fringes with the intensity `4 cos²(k s·a/2)` in the direction `s`, where `a` is their separation.

## Physical assumptions
Those of `Diffraction/Helmholtz.lean`: scalar monochromatic light, here with a common
polarization. The two openings act as coherent point sources.

## Main results
- `timeAverage_sq_re_add`: the average of the square of the sum of two real fields
- `normSq_add_eq_intensity`: **`I = I₁ + I₂ + 2 √(I₁ I₂) cos δ`**
- `tendsto_young_intensity`: **Young's fringes**

## References
- M. Born, E. Wolf, *Principles of Optics*
-/

@[expose] public section

open Complex PhysicsMath.Mathematics PhysicsMath.Optics.Interfaces
open PhysicsMath.Optics.Diffraction Filter
open scoped Topology Matrix ComplexConjugate Real

namespace PhysicsMath.Optics.Interference

/-- The average over a period of the square of the sum of two real monochromatic fields with the
complex amplitudes `a` and `b` is `|a + b|²/2`. -/
theorem timeAverage_sq_re_add {ω : ℝ} (hω : ω ≠ 0) (a b : ℂ) :
    (2 * π / ω)⁻¹ * ∫ t in (0 : ℝ)..2 * π / ω,
        ((a * exp (-(I * ω * t))).re + (b * exp (-(I * ω * t))).re) ^ 2
      = normSq (a + b) / 2 := by
  have h : ∀ t : ℝ, ((a * exp (-(I * ω * t))).re + (b * exp (-(I * ω * t))).re) ^ 2
      = ((a + b) * exp (-(I * ω * t))).re * ((a + b) * exp (-(I * ω * t))).re := by
    intro t
    rw [add_mul, add_re, sq]
  simp only [h]
  rw [timeAverage_re_mul_re hω, mul_conj, ofReal_re]

/-- **Interference of two beams** of intensities `I₁`, `I₂` with phases `α`, `β`. -/
theorem normSq_add_eq_intensity {I₁ I₂ : ℝ} (h₁ : 0 ≤ I₁) (h₂ : 0 ≤ I₂) (α β : ℝ) :
    normSq (√I₁ * exp (I * α) + √I₂ * exp (I * β))
      = I₁ + I₂ + 2 * √(I₁ * I₂) * Real.cos (α - β) := by
  have h : ∀ γ : ℝ, exp (I * γ) = (Real.cos γ : ℂ) + (Real.sin γ : ℂ) * I := by
    intro γ
    rw [mul_comm, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  have e : (√I₁ : ℂ) * exp (I * α) + √I₂ * exp (I * β)
      = ((√I₁ * Real.cos α + √I₂ * Real.cos β : ℝ) : ℂ)
        + ((√I₁ * Real.sin α + √I₂ * Real.sin β : ℝ) : ℂ) * I := by
    rw [h, h]
    push_cast
    ring
  rw [e, normSq_add_mul_I, Real.sqrt_mul h₁, Real.cos_sub]
  linear_combination (Real.cos α ^ 2 + Real.sin α ^ 2) * Real.sq_sqrt h₁
    + (Real.cos β ^ 2 + Real.sin β ^ 2) * Real.sq_sqrt h₂
    + I₁ * Real.cos_sq_add_sin_sq α + I₂ * Real.cos_sq_add_sin_sq β

/-- The far-field intensity of point sources: `R² |U(Rs)|² → |∑ c_j e^{-ik s·y_j}|²`. -/
theorem tendsto_farField_intensity {ι : Type*} [Fintype ι] (k : ℝ) (y : ι → Fin 3 → ℝ)
    (c : ι → ℂ) {s : Fin 3 → ℝ} (hs : radius s = 1) :
    Tendsto (fun R : ℝ => R ^ 2 * normSq (pointSources k y c (R • s))) atTop
      (𝓝 (normSq (sourcesAmplitude k y c s))) := by
  have h := (continuous_normSq.tendsto _).comp (tendsto_farField_pointSources k y c hs)
  refine h.congr fun R => ?_
  have e : normSq (exp (-(I * k * R))) = 1 := by
    have : -(I * k * R) = ((-(k * R) : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [this, normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow]
  rw [Function.comp_apply, normSq_mul, normSq_mul, e, normSq_ofReal, sq, mul_one]

/-- `|1 + e^{-iδ}|² = 4 cos²(δ/2)`. -/
theorem normSq_one_add_exp (δ : ℝ) : normSq (1 + exp (-(I * δ))) = 4 * Real.cos (δ / 2) ^ 2 := by
  have h := normSq_add_eq_intensity zero_le_one zero_le_one 0 (-δ)
  simp only [Real.sqrt_one, ofReal_one, one_mul, ofReal_zero, mul_zero, exp_zero, ofReal_neg,
    mul_neg, zero_sub, neg_neg] at h
  have h2 : Real.cos δ = 2 * Real.cos (δ / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]
    ring_nf
  rw [h, h2]
  ring

/-- **Young's fringes**: two equal coherent point sources with the separation `a` give the
intensity `4 cos²(k s·a/2)/R²` in the direction `s`: bright for `k s·a ∈ 2πℤ` and dark for
`k s·a ∈ π + 2πℤ`. -/
theorem tendsto_young_intensity (k : ℝ) (a : Fin 3 → ℝ) {s : Fin 3 → ℝ} (hs : radius s = 1) :
    Tendsto (fun R : ℝ => R ^ 2 * normSq (pointSources k ![0, a] (fun _ => 1) (R • s))) atTop
      (𝓝 (4 * Real.cos (k * (s ⬝ᵥ a) / 2) ^ 2)) := by
  have h := tendsto_farField_intensity k ![0, a] (fun _ => 1) hs
  have e : sourcesAmplitude k ![0, a] (fun _ => 1) s = 1 + exp (-(I * (k * (s ⬝ᵥ a) : ℝ))) := by
    simp [sourcesAmplitude, Fin.sum_univ_two, mul_assoc]
  rwa [e, normSq_one_add_exp] at h

end PhysicsMath.Optics.Interference
