module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import PhysicsMath.Mathematics.GaussianOverlap

/-!
# The luminosity of colliding bunches and van der Meer's scan

Two bunches of one particle each (the densities are normalized) with Gaussian profiles meet head
on with the speed of light. The number of events per unit of cross section,
`2c ∫ ρ₁ ρ₂ d³x dt`, is `1/(2π √((σ₁ₓ² + σ₂ₓ²)(σ₁ᵧ² + σ₂ᵧ²)))`, `1/(4π σₓ σᵧ)` for equal
widths, whatever the lengths of the bunches. Shifting one beam by `d` multiplies it by
`exp(-d²/(2(σ₁ₓ² + σ₂ₓ²)))`, and the area under the curve of a scan divided by its height,
`√(2π(σ₁ₓ² + σ₂ₓ²))`, measures the width of the overlap without knowledge of the numbers of
particles.

## Physical assumptions
- Inputs that describe the system: rigid bunches with Gaussian densities that factorize, moving
  along `z` with `±c`, no crossing angle, no forces between them.

Units with `c = 1`.

## Main definitions
- `bunchDensity`, `luminosity`

## Main results
- `luminosity_eq`, `luminosity_equal_widths`, `luminosity_offset`, `scan_area_div_height`

## References
- S. van der Meer, *Stochastic cooling and the accumulation of antiprotons*, Rev. Mod. Phys.
  **57**, 689 (1985), doi 10.1103/RevModPhys.57.689
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace PhysicsMath.Electromagnetism.ParticleBeams

open PhysicsMath.Mathematics

/-- The density of a bunch with the widths `σx`, `σy`, `σz`, whose centre is at
`(d, 0, u t)`. -/
noncomputable def bunchDensity (σx σy σz : ℝ≥0) (d u x y z t : ℝ) : ℝ :=
  gaussianPDFReal d (σx ^ 2) x * gaussianPDFReal 0 (σy ^ 2) y * gaussianPDFReal (u * t) (σz ^ 2) z

/-- The **luminosity** of one crossing, `2 ∫ ρ₁ ρ₂ d³x dt`, the first beam shifted by `d` in
`x`. -/
noncomputable def luminosity (σ₁x σ₁y σ₁z σ₂x σ₂y σ₂z : ℝ≥0) (d : ℝ) : ℝ :=
  2 * ∫ t : ℝ, ∫ z : ℝ, ∫ y : ℝ, ∫ x : ℝ,
    bunchDensity σ₁x σ₁y σ₁z d 1 x y z t * bunchDensity σ₂x σ₂y σ₂z 0 (-1) x y z t

variable {σ₁x σ₁y σ₁z σ₂x σ₂y σ₂z σx σy σz : ℝ≥0}

/-- The overlap of the two profiles in `x` and in `y`; the lengths of the bunches drop out. -/
theorem luminosity_eq_overlap (h1x : σ₁x ≠ 0) (h1y : σ₁y ≠ 0) (h1z : σ₁z ≠ 0) (h2x : σ₂x ≠ 0)
    (h2y : σ₂y ≠ 0) (h2z : σ₂z ≠ 0) (d : ℝ) :
    luminosity σ₁x σ₁y σ₁z σ₂x σ₂y σ₂z d
      = gaussianPDFReal 0 (σ₁x ^ 2 + σ₂x ^ 2) d * gaussianPDFReal 0 (σ₁y ^ 2 + σ₂y ^ 2) 0 := by
  have hsq : ∀ {a : ℝ≥0}, a ≠ 0 → a ^ 2 ≠ 0 := fun h => pow_ne_zero 2 h
  set Ox := gaussianPDFReal 0 (σ₁x ^ 2 + σ₂x ^ 2) d with hOx
  set Oy := gaussianPDFReal 0 (σ₁y ^ 2 + σ₂y ^ 2) 0 with hOy
  set V := σ₁z ^ 2 + σ₂z ^ 2 with hV
  have hV0 : V ≠ 0 := fun h => hsq h1z (add_eq_zero.1 h).1
  have hx : ∀ t z y : ℝ, ∫ x : ℝ,
      bunchDensity σ₁x σ₁y σ₁z d 1 x y z t * bunchDensity σ₂x σ₂y σ₂z 0 (-1) x y z t
      = Ox * (gaussianPDFReal 0 (σ₁y ^ 2) y * gaussianPDFReal 0 (σ₂y ^ 2) y)
        * (gaussianPDFReal (1 * t) (σ₁z ^ 2) z * gaussianPDFReal (-1 * t) (σ₂z ^ 2) z) := by
    intro t z y
    have e : ∀ x : ℝ,
        bunchDensity σ₁x σ₁y σ₁z d 1 x y z t * bunchDensity σ₂x σ₂y σ₂z 0 (-1) x y z t
        = (gaussianPDFReal d (σ₁x ^ 2) x * gaussianPDFReal 0 (σ₂x ^ 2) x)
          * ((gaussianPDFReal 0 (σ₁y ^ 2) y * gaussianPDFReal 0 (σ₂y ^ 2) y)
          * (gaussianPDFReal (1 * t) (σ₁z ^ 2) z * gaussianPDFReal (-1 * t) (σ₂z ^ 2) z)) :=
      fun x => by
        simp only [bunchDensity]
        ring
    simp only [e]
    rw [integral_mul_const, integral_gaussianPDFReal_mul (hsq h1x) (hsq h2x), sub_zero, ← hOx]
    ring
  have hz : ∀ t : ℝ, ∫ z : ℝ, ∫ y : ℝ, ∫ x : ℝ,
      bunchDensity σ₁x σ₁y σ₁z d 1 x y z t * bunchDensity σ₂x σ₂y σ₂z 0 (-1) x y z t
      = Ox * Oy * gaussianPDFReal 0 V (2 * t) := by
    intro t
    have hy : ∀ z : ℝ, ∫ y : ℝ, ∫ x : ℝ,
        bunchDensity σ₁x σ₁y σ₁z d 1 x y z t * bunchDensity σ₂x σ₂y σ₂z 0 (-1) x y z t
        = Ox * Oy
          * (gaussianPDFReal (1 * t) (σ₁z ^ 2) z * gaussianPDFReal (-1 * t) (σ₂z ^ 2) z) := by
      intro z
      simp only [hx]
      rw [integral_mul_const, integral_const_mul,
        integral_gaussianPDFReal_mul (hsq h1y) (hsq h2y), sub_zero, ← hOy]
    simp only [hy]
    rw [integral_const_mul, integral_gaussianPDFReal_mul (hsq h1z) (hsq h2z), ← hV,
      show 1 * t - -1 * t = 2 * t by ring]
  have ht : ∫ t : ℝ, gaussianPDFReal 0 V (2 * t) = 2⁻¹ := by
    rw [Measure.integral_comp_mul_left (gaussianPDFReal 0 V) 2,
      integral_gaussianPDFReal_eq_one 0 hV0, smul_eq_mul, mul_one, abs_inv, abs_two]
  rw [luminosity]
  simp only [hz]
  rw [integral_const_mul, ht]
  ring

private theorem gaussianPDFReal_add_sq (a b : ℝ≥0) (d : ℝ) :
    gaussianPDFReal 0 (a ^ 2 + b ^ 2) d = (√(2 * π * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2)))⁻¹
      * exp (-d ^ 2 / (2 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2))) := by
  rw [gaussianPDFReal, sub_zero]
  push_cast
  ring_nf

/-- **The luminosity** of Gaussian bunches with unequal widths and the offset `d`. -/
theorem luminosity_eq (h1x : σ₁x ≠ 0) (h1y : σ₁y ≠ 0) (h1z : σ₁z ≠ 0) (h2x : σ₂x ≠ 0)
    (h2y : σ₂y ≠ 0) (h2z : σ₂z ≠ 0) (d : ℝ) :
    luminosity σ₁x σ₁y σ₁z σ₂x σ₂y σ₂z d
      = 1 / (2 * π * √(((σ₁x : ℝ) ^ 2 + (σ₂x : ℝ) ^ 2) * ((σ₁y : ℝ) ^ 2 + (σ₂y : ℝ) ^ 2)))
        * exp (-d ^ 2 / (2 * ((σ₁x : ℝ) ^ 2 + (σ₂x : ℝ) ^ 2))) := by
  rw [luminosity_eq_overlap h1x h1y h1z h2x h2y h2z, gaussianPDFReal_add_sq,
    gaussianPDFReal_add_sq, zero_pow two_ne_zero, neg_zero, zero_div, exp_zero, mul_one]
  have a : 0 ≤ (σ₁x : ℝ) ^ 2 + (σ₂x : ℝ) ^ 2 := by positivity
  have h2π : 0 ≤ 2 * π := two_pi_pos.le
  have e : √(2 * π * ((σ₁x : ℝ) ^ 2 + (σ₂x : ℝ) ^ 2))
        * √(2 * π * ((σ₁y : ℝ) ^ 2 + (σ₂y : ℝ) ^ 2))
      = 2 * π * √(((σ₁x : ℝ) ^ 2 + (σ₂x : ℝ) ^ 2) * ((σ₁y : ℝ) ^ 2 + (σ₂y : ℝ) ^ 2)) := by
    rw [sqrt_mul h2π, sqrt_mul h2π, sqrt_mul a]
    linear_combination (√((σ₁x : ℝ) ^ 2 + (σ₂x : ℝ) ^ 2) * √((σ₁y : ℝ) ^ 2 + (σ₂y : ℝ) ^ 2))
      * mul_self_sqrt h2π
  rw [one_div, ← e, mul_inv]
  ring

/-- **Equal widths**: `1/(4π σₓ σᵧ)`, times `exp(-d²/(4σₓ²))` for beams shifted by `d`. -/
theorem luminosity_equal_widths (hx : σx ≠ 0) (hy : σy ≠ 0) (hz : σz ≠ 0) (d : ℝ) :
    luminosity σx σy σz σx σy σz d
      = 1 / (4 * π * σx * σy) * exp (-d ^ 2 / (4 * (σx : ℝ) ^ 2)) := by
  rw [luminosity_eq hx hy hz hx hy hz]
  have e : √(((σx : ℝ) ^ 2 + (σx : ℝ) ^ 2) * ((σy : ℝ) ^ 2 + (σy : ℝ) ^ 2))
      = 2 * σx * σy := by
    rw [show ((σx : ℝ) ^ 2 + (σx : ℝ) ^ 2) * ((σy : ℝ) ^ 2 + (σy : ℝ) ^ 2)
        = (2 * σx * σy) ^ 2 by ring, sqrt_sq (by positivity)]
  rw [e]
  ring_nf

/-- **The scan of van der Meer**: the area under the curve of the luminosity against the offset,
divided by its height, is `√(2π(σ₁ₓ² + σ₂ₓ²))`; for equal widths `2√π σₓ`. -/
theorem scan_area_div_height (h1x : σ₁x ≠ 0) (h1y : σ₁y ≠ 0) (h1z : σ₁z ≠ 0) (h2x : σ₂x ≠ 0)
    (h2y : σ₂y ≠ 0) (h2z : σ₂z ≠ 0) :
    (∫ d, luminosity σ₁x σ₁y σ₁z σ₂x σ₂y σ₂z d) / luminosity σ₁x σ₁y σ₁z σ₂x σ₂y σ₂z 0
      = √(2 * π * ((σ₁x : ℝ) ^ 2 + (σ₂x : ℝ) ^ 2)) := by
  have hx : σ₁x ^ 2 + σ₂x ^ 2 ≠ 0 := fun h => pow_ne_zero 2 h1x (add_eq_zero.1 h).1
  have hy : σ₁y ^ 2 + σ₂y ^ 2 ≠ 0 := fun h => pow_ne_zero 2 h1y (add_eq_zero.1 h).1
  simp only [luminosity_eq_overlap h1x h1y h1z h2x h2y h2z]
  rw [integral_mul_const, integral_gaussianPDFReal_eq_one 0 hx, one_mul,
    div_mul_cancel_right₀ (gaussianPDFReal_pos _ _ _ hy).ne', gaussianPDFReal_add_sq,
    zero_pow two_ne_zero, neg_zero, zero_div, exp_zero, mul_one, inv_inv]

theorem scan_area_div_height_equal (hx : σx ≠ 0) (hy : σy ≠ 0) (hz : σz ≠ 0) :
    (∫ d, luminosity σx σy σz σx σy σz d) / luminosity σx σy σz σx σy σz 0
      = 2 * √π * σx := by
  rw [scan_area_div_height hx hy hz hx hy hz,
    show 2 * π * ((σx : ℝ) ^ 2 + (σx : ℝ) ^ 2) = (2 * σx) ^ 2 * π by ring,
    sqrt_mul (sq_nonneg _), sqrt_sq (by positivity)]
  ring

end PhysicsMath.Electromagnetism.ParticleBeams
