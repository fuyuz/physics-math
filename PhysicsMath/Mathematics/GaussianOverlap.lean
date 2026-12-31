module

public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The overlap of two Gaussians

`∫ g(m₁, v₁) g(m₂, v₂) dx = g(0, v₁ + v₂)(m₁ - m₂)` for the densities of normal distributions.
Pure analysis; no physical assumption is used.

## Main results
- `gaussianPDFReal_mul_gaussianPDFReal`, `integral_gaussianPDFReal_mul`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace PhysicsMath.Mathematics

variable {m₁ m₂ : ℝ} {v₁ v₂ : ℝ≥0}

/-- The product of two Gaussian densities is a multiple of a third one. -/
theorem gaussianPDFReal_mul_gaussianPDFReal (h1 : v₁ ≠ 0) (h2 : v₂ ≠ 0) (x : ℝ) :
    gaussianPDFReal m₁ v₁ x * gaussianPDFReal m₂ v₂ x
      = gaussianPDFReal 0 (v₁ + v₂) (m₁ - m₂)
        * gaussianPDFReal ((m₁ * v₂ + m₂ * v₁) / (v₁ + v₂)) (v₁ * v₂ / (v₁ + v₂)) x := by
  have p1 : (0 : ℝ) < v₁ := NNReal.coe_pos.2 (pos_of_ne_zero h1)
  have p2 : (0 : ℝ) < v₂ := NNReal.coe_pos.2 (pos_of_ne_zero h2)
  have ps : (0 : ℝ) < (v₁ : ℝ) + v₂ := add_pos p1 p2
  simp only [gaussianPDFReal, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, sub_zero]
  have hc : (√(2 * π * v₁))⁻¹ * (√(2 * π * v₂))⁻¹
      = (√(2 * π * (v₁ + v₂)))⁻¹ * (√(2 * π * (v₁ * v₂ / (v₁ + v₂))))⁻¹ := by
    rw [← mul_inv, ← mul_inv, ← sqrt_mul (by positivity), ← sqrt_mul (by positivity)]
    congr 2
    field_simp
  have he : -(x - m₁) ^ 2 / (2 * v₁) + -(x - m₂) ^ 2 / (2 * v₂)
      = -(m₁ - m₂) ^ 2 / (2 * (v₁ + v₂))
        + -(x - (m₁ * v₂ + m₂ * v₁) / (v₁ + v₂)) ^ 2 / (2 * (v₁ * v₂ / (v₁ + v₂))) := by
    have := p1.ne'
    have := p2.ne'
    have := ps.ne'
    field_simp
    ring
  rw [mul_mul_mul_comm, ← exp_add, hc, he, exp_add, mul_mul_mul_comm]

/-- **The overlap**: `∫ g(m₁, v₁) g(m₂, v₂) = g(0, v₁ + v₂)(m₁ - m₂)`. -/
theorem integral_gaussianPDFReal_mul (h1 : v₁ ≠ 0) (h2 : v₂ ≠ 0) (m₁ m₂ : ℝ) :
    ∫ x, gaussianPDFReal m₁ v₁ x * gaussianPDFReal m₂ v₂ x
      = gaussianPDFReal 0 (v₁ + v₂) (m₁ - m₂) := by
  simp only [gaussianPDFReal_mul_gaussianPDFReal h1 h2]
  have h : v₁ * v₂ / (v₁ + v₂) ≠ 0 :=
    div_ne_zero (mul_ne_zero h1 h2) fun h => h1 (add_eq_zero.1 h).1
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ h, mul_one]

end PhysicsMath.Mathematics
