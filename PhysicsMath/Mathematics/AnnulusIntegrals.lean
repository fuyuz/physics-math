module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Integrals of radial functions over an annulus of the plane

`∫_{r₀ < |z| ≤ R} g(|z|) dA = 2π ∫_{r₀}^R r g(r) dr`. Pure analysis; no physical assumption is
used.

## Main results
- `integral_annulus`
-/

@[expose] public section

open MeasureTheory Set Real

namespace PhysicsMath.Mathematics

/-- The annulus `r₀ < |z| ≤ R` of the complex plane. -/
def annulus (r₀ R : ℝ) : Set ℂ := {z | ‖z‖ ∈ Ioc r₀ R}

theorem measurableSet_annulus (r₀ R : ℝ) : MeasurableSet (annulus r₀ R) :=
  measurable_norm measurableSet_Ioc

/-- The integral of a radial function over an annulus. -/
theorem integral_annulus (g : ℝ → ℝ) {r₀ R : ℝ} (h0 : 0 ≤ r₀) (h : r₀ ≤ R) :
    ∫ z in annulus r₀ R, g ‖z‖ = 2 * π * ∫ r in r₀..R, r * g r := by
  have h1 : ∫ z in annulus r₀ R, g ‖z‖ = ∫ z : ℂ, (Ioc r₀ R).indicator g ‖z‖ := by
    rw [← integral_indicator (measurableSet_annulus r₀ R)]
    rfl
  have h2 : ∫ y in Ioi (0 : ℝ), y ^ (Module.finrank ℝ ℂ - 1) • (Ioc r₀ R).indicator g y
      = ∫ r in r₀..R, r * g r := by
    have h3 : ∀ y : ℝ, y ^ (Module.finrank ℝ ℂ - 1) • (Ioc r₀ R).indicator g y
        = (Ioc r₀ R).indicator (fun r => r * g r) y := by
      intro y
      rw [Complex.finrank_real_complex]
      by_cases hy : y ∈ Ioc r₀ R <;> simp [hy]
    simp only [h3]
    rw [intervalIntegral.integral_of_le h, setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right
        (show Ioc r₀ R ⊆ Ioi 0 from fun y hy => h0.trans_lt hy.1)]
  have hball : volume.real (Metric.ball (0 : ℂ) 1) = π := by
    simp [Measure.real, Complex.volume_ball]
  rw [h1, integral_fun_norm_addHaar volume ((Ioc r₀ R).indicator g), h2, hball,
    Complex.finrank_real_complex]
  simp [smul_eq_mul, mul_assoc]

/-- The integral of the inverse square of the distance over an annulus. -/
theorem integral_annulus_inv_sq {r₀ R : ℝ} (h0 : 0 < r₀) (h : r₀ ≤ R) :
    ∫ z in annulus r₀ R, (‖z‖ ^ 2)⁻¹ = 2 * π * Real.log (R / r₀) := by
  rw [integral_annulus (fun r => (r ^ 2)⁻¹) h0.le h]
  have h2 : ∀ r : ℝ, r * (r ^ 2)⁻¹ = r⁻¹ := by
    intro r
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · field_simp
  simp only [h2]
  rw [integral_inv_of_pos h0 (h0.trans_le h)]

end PhysicsMath.Mathematics
