module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PhysicsMath.ContinuumMechanics.Foundations.Basic
public import PhysicsMath.Mathematics.CycleAverage

/-!
# The mean power of a source with an axis

The energy of sound flows with `p v` (`Acoustics.lean`). For a field that is symmetric about the
third axis, the mean power through the sphere of radius `r` is the integral over the polar angle
of the average over a period of the radial flux.

## Main definitions
- `onSphere r θ`: the point with the radius `r` and the polar angle `θ`
- `radialFlow v r θ t`: the radial component of the velocity there
- `meanPower ω p v r`

## References
- L. D. Landau, E. M. Lifshitz, *Fluid Mechanics*, §69
-/

@[expose] public section

open Real PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics

namespace PhysicsMath.FluidDynamics.Sound

/-- The point with the distance `r` from the centre and the polar angle `θ`. -/
noncomputable def onSphere (r θ : ℝ) : Fin 3 → ℝ := ![r * sin θ, 0, r * cos θ]

/-- The radial component of the velocity at the point `onSphere r θ` at the time `t`. -/
noncomputable def radialFlow (v : VectorField) (r θ t : ℝ) : ℝ :=
  ∑ i : Fin 3, onSphere r θ i / r * v (event t (onSphere r θ)) i

/-- The **mean power** through the sphere of radius `r`, for fields that are symmetric about the
third axis: `2πr² ∫₀^π ⟨p v_r⟩ sin θ dθ`, with the average over a period of the frequency `ω`. -/
noncomputable def meanPower (ω : ℝ) (p : ScalarField) (v : VectorField) (r : ℝ) : ℝ :=
  2 * π * r ^ 2 * ∫ θ in (0 : ℝ)..π,
    cycleAverage ω (fun t => p (event t (onSphere r θ)) * radialFlow v r θ t) * sin θ

end PhysicsMath.FluidDynamics.Sound
