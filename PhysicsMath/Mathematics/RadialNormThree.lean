module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import PhysicsMath.Mathematics.RadialIntegralThree

/-!
# Integrals of radial functions on three-dimensional Euclidean space

`integral_comp_radius_fin_three` on `EuclideanSpace ℝ (Fin 3)` with its norm.

## Main results
- `integral_comp_norm_fin_three`: `∫ f(|x|) dx = 4π ∫_0^∞ r² f(r) dr`
-/

@[expose] public section

open MeasureTheory Set Real

namespace PhysicsMath.Mathematics

/-- **Polar coordinates** in three dimensions: `∫ f(‖x‖) dx = 4π ∫_0^∞ r² f(r) dr`. -/
theorem integral_comp_norm_fin_three (f : ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 3), f ‖x‖ = 4 * π * ∫ r in Ioi (0 : ℝ), r ^ 2 * f r := by
  have h := integral_comp_radius_fin_three f
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
  simpa only [radius_eq_norm, smul_eq_mul] using h

end PhysicsMath.Mathematics
