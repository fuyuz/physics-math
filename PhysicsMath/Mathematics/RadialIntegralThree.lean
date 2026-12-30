module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import PhysicsMath.Mathematics.RadialIntegrals
public import PhysicsMath.Mathematics.Radius

/-!
# Polar coordinates in three dimensions

Pure analysis; no physical assumption is used.

## Main results
- `integral_comp_radius_fin_three`: `∫ f(|y|) d³y = 4π ∫₀^∞ r² f(r) dr`
-/

@[expose] public section

open MeasureTheory Set Real

namespace PhysicsMath.Mathematics

/-- **Polar coordinates**: `∫ f(|y|) dy = 4π ∫_0^∞ r² f(r) dr` in three dimensions. -/
theorem integral_comp_radius_fin_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ y : Fin 3 → ℝ, f (radius y) = (4 * π) • ∫ r in Ioi (0 : ℝ), r ^ 2 • f r := by
  have hball : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = π * 4 / 3 := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow,
      one_mul, ENNReal.toReal_ofReal (by positivity)]
  rw [integral_comp_radius, hball, show (3 : ℕ) - 1 = 2 from rfl]
  congr 1
  push_cast
  ring

end PhysicsMath.Mathematics
