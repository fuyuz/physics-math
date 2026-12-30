module

public import PhysicsMath.ContinuumMechanics.Foundations.Postulates

/-!
# Postulate of a Newtonian fluid

## Physical assumptions
- **Newtonian fluid** (`IsNewtonianStress`): the stress is `σ = -p 1 + C (∇v)`, where `C` is a
  linear map that is isotropic (`IsIsotropicResponse`). Beyond the pressure, the stress is linear in
  the velocity gradient, and the fluid has no preferred direction. This describes water and air
  well, not polymer solutions or suspensions.

The fluid also obeys the laws of continuum mechanics (the balance of mass and momentum, see
`ContinuumMechanics/Foundations/Postulates.lean`), used here in their differential forms
`SolvesContinuity` and `SolvesMomentum`. The relation between pressure and density and the body
force are inputs.

Most results of this theory start from the form `C G = isotropicStress lam mu G`. That the balance
laws and the isotropy of `C` give this form is proved in `BalanceLaws.lean`.

## Not covered
- Boundaries: the fluid fills all of space here. For the flow between walls, with bounds that hold
  for turbulent flows too, see `FluidDynamics/Layers/` and `FluidDynamics/ShearFlows/`.
- Shock waves.
- Heat conduction, and viscosities that depend on temperature and density: see
  `FluidDynamics/HeatConducting/`. Here the viscosities are constants.
- The existence of smooth solutions of the Navier–Stokes equations for all times. Nothing here
  depends on it.

## References
- L. D. Landau, E. M. Lifshitz, *Fluid Mechanics*, §15
- M. E. Gurtin, *An Introduction to Continuum Mechanics*, Ch. VIII
-/

@[expose] public section

open scoped Matrix

namespace PhysicsMath.FluidDynamics.Viscous

open PhysicsMath.ContinuumMechanics

/-- **Newtonian fluid**: the stress `σ` is the pressure `p` plus a linear and isotropic function `C`
of the velocity gradient, `σ x = -(p x) 1 + C (∇v x)`. -/
structure IsNewtonianStress (C : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ)
    (p : ScalarField) (v : VectorField) (σ : TensorField) : Prop where
  /-- The fluid has no preferred direction. -/
  isotropic : IsIsotropicResponse C
  /-- The stress beyond the pressure is linear in the velocity gradient. -/
  stress_eq : ∀ x, σ x = -(p x) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + C (gradient v x)

end PhysicsMath.FluidDynamics.Viscous
