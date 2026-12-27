module

public import PhysicsMath.ContinuumMechanics.Foundations.Basic

/-!
# Postulate of an ideal fluid

## Physical assumptions
- **Ideal fluid** (`IsIdealStress`): the stress is only a pressure, `σ = -p 1`. Neighbouring parts
  of the fluid push on each other along the normal of the surface between them, equally in all
  directions, and there is no friction.

The fluid also obeys the laws of continuum mechanics (the balance of mass and momentum, see
`ContinuumMechanics/Foundations/Postulates.lean`), used here in their differential forms
`SolvesContinuity` and `SolvesMomentum`. The relation between pressure and density (for example a
constant density, or a barotropic equation of state) is an input, as is the body force.

## Not covered
- Boundaries: the fluid fills all of space.
- Shock waves and other discontinuities.
- Viscosity (see `FluidDynamics/Viscous/`), heat conduction and turbulence.

## References
- L. D. Landau, E. M. Lifshitz, *Fluid Mechanics*, §2
-/

@[expose] public section

open scoped Matrix

namespace PhysicsMath.FluidDynamics.Ideal

open PhysicsMath.ContinuumMechanics

/-- **Ideal fluid**: the stress `σ` is only the pressure `p`, `σ x = -(p x) 1`. -/
def IsIdealStress (p : ScalarField) (σ : TensorField) : Prop :=
  ∀ x, σ x = -(p x) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

end PhysicsMath.FluidDynamics.Ideal
