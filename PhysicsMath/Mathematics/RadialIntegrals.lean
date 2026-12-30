module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import PhysicsMath.Mathematics.Radius

/-!
# Polar coordinates for radial functions in every dimension

Pure analysis; no physical assumption is used.

## Main results
- `integral_comp_radius`: `∫ f(|y|) d^dy = d |B₁| ∫₀^∞ r^(d-1) f(r) dr`
-/

@[expose] public section

open MeasureTheory Set

namespace PhysicsMath.Mathematics

/-- **Polar coordinates** for a radial function in `d ≠ 0` dimensions:
`∫ f(|y|) dy = d |B₁| ∫_0^∞ r^(d-1) f(r) dr`, where `|B₁|` is the volume of the unit ball. -/
theorem integral_comp_radius {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    [NeZero d] (f : ℝ → E) :
    ∫ y : Fin d → ℝ, f (radius y)
      = ((d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))
          • ∫ r in Ioi (0 : ℝ), r ^ (d - 1) • f r := by
  have h : ∫ y : Fin d → ℝ, f (radius y) = ∫ x : EuclideanSpace ℝ (Fin d), f ‖x‖ := by
    rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
    simp only [radius_eq_norm]
  rw [h, integral_fun_norm_addHaar volume, finrank_euclideanSpace_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]

end PhysicsMath.Mathematics
