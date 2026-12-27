module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import PhysicsMath.ContinuumMechanics.Thermodynamics.Postulates
public import PhysicsMath.FluidDynamics.Viscous.NavierStokes

/-!
# Postulates of a heat-conducting viscous fluid

## Physical assumptions
- **Constitutive functions** (`Fluid`): at every event the internal energy `e`, the entropy `s`, the
  pressure `p`, the viscosities `lam` and `mu` and the thermal conductivity `k` are functions of the
  temperature `T` and the density `ρ` there. No relation between these functions, and no sign of a
  coefficient, is assumed. They do not depend on the history of the fluid or on further state
  variables.
- **Stress** (`Fluid.stress`): `σ = -p 1 + lam (div v) 1 + mu (∇v + ∇vᵀ)`, the stress of a Newtonian
  fluid (`Viscous/Postulates.lean`).
- **Heat flux** (`Fluid.heatFlux`): `q = -k ∇T`, Fourier's law, which follows from linearity and
  isotropy (`ContinuumMechanics/Thermodynamics/FourierLaw.lean`).
- **Processes** (`Fluid.IsProcess`): fields that obey the balance of mass, momentum and energy. The
  body force `b` and the heat supply `r` are inputs that can be chosen freely. This is an essential
  assumption of the argument of Coleman and Noll: every smooth density (with the continuity
  equation) and temperature can then be realized, by supplying the force and the heat they need.

The balance of angular momentum holds in every process, because the stress is symmetric. The second
law itself is `IsSecondLaw`; `Fluid.SatisfiesSecondLaw` says that no process of the fluid violates
it.

## Not covered
- Boundaries: the fluid fills all of space.
- Shock waves, turbulence, and the existence of solutions of the equations.
- Radiation as a field: it enters only through the supply `r`.
- Fluids with memory (viscoelastic fluids), with higher gradients, or with further state variables
  such as concentrations or internal variables.

## References
- B. D. Coleman, W. Noll, *The thermodynamics of elastic materials with heat conduction and
  viscosity*, Arch. Rational Mech. Anal. **13** (1963) 167
- L. D. Landau, E. M. Lifshitz, *Fluid Mechanics*, §49
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open PhysicsMath.ContinuumMechanics.Thermodynamics PhysicsMath.FluidDynamics.Viscous

namespace PhysicsMath.FluidDynamics.HeatConducting

/-- A **heat-conducting viscous fluid**, described by constitutive functions of the temperature `T`
and the density `ρ`, in this order. -/
structure Fluid where
  /-- The internal energy `e(T, ρ)` per mass. -/
  energy : ℝ → ℝ → ℝ
  /-- The entropy `s(T, ρ)` per mass. -/
  entropy : ℝ → ℝ → ℝ
  /-- The pressure `p(T, ρ)`. -/
  pressure : ℝ → ℝ → ℝ
  /-- The viscosity `lam(T, ρ)`; the bulk viscosity is `lam + 2 mu / 3`. -/
  lam : ℝ → ℝ → ℝ
  /-- The shear viscosity `mu(T, ρ)`. -/
  mu : ℝ → ℝ → ℝ
  /-- The thermal conductivity `k(T, ρ)`. -/
  conductivity : ℝ → ℝ → ℝ

namespace Fluid

/-- The states of a fluid: positive temperature and density. -/
def states : Set (ℝ × ℝ) := Set.Ioi 0 ×ˢ Set.Ioi 0

/-- The constitutive functions are continuously differentiable for `T, ρ > 0`. -/
structure IsSmooth (F : Fluid) : Prop where
  energy : ContDiffOn ℝ 1 (Function.uncurry F.energy) states
  entropy : ContDiffOn ℝ 1 (Function.uncurry F.entropy) states
  pressure : ContDiffOn ℝ 1 (Function.uncurry F.pressure) states
  lam : ContDiffOn ℝ 1 (Function.uncurry F.lam) states
  mu : ContDiffOn ℝ 1 (Function.uncurry F.mu) states
  conductivity : ContDiffOn ℝ 1 (Function.uncurry F.conductivity) states

variable (F : Fluid) (ρ : ScalarField) (v : VectorField) (T : ScalarField)

/-- The field `e(T, ρ)`. -/
def energyField : ScalarField := fun x => F.energy (T x) (ρ x)

/-- The field `s(T, ρ)`. -/
def entropyField : ScalarField := fun x => F.entropy (T x) (ρ x)

/-- The field `p(T, ρ)`. -/
def pressureField : ScalarField := fun x => F.pressure (T x) (ρ x)

/-- The stress `-p 1 + lam (div v) 1 + mu (∇v + ∇vᵀ)`, with `p`, `lam` and `mu` taken at the
temperature and density of the event. -/
noncomputable def stress : TensorField := fun x =>
  newtonianStress (F.lam (T x) (ρ x)) (F.mu (T x) (ρ x)) (F.pressureField ρ T) v x

/-- The heat flux `-k ∇T`. -/
noncomputable def heatFlux : VectorField := fun x =>
  -(F.conductivity (T x) (ρ x) • spatialGradient T x)

/-- A **process** of the fluid: smooth fields `ρ > 0`, `v`, `T > 0`, a body force `b` and a heat
supply `r` that obey the balance of mass, momentum and energy. -/
structure IsProcess (b : VectorField) (r : ScalarField) : Prop where
  contDiff_density : ContDiff ℝ 1 ρ
  contDiff_velocity : ContDiff ℝ 2 v
  contDiff_temperature : ContDiff ℝ 2 T
  density_pos : ∀ x, 0 < ρ x
  temperature_pos : ∀ x, 0 < T x
  continuous_bodyForce : Continuous b
  continuous_supply : Continuous r
  mass : IsMassConserved ρ v
  momentum : IsMomentumBalanced ρ v (F.stress ρ v T) b
  energy : IsEnergyBalanced ρ (F.energyField ρ T) v (F.stress ρ v T) (F.heatFlux ρ T) b r

/-- The **second law holds in every process** of the fluid. -/
def SatisfiesSecondLaw : Prop :=
  ∀ (ρ : ScalarField) (v : VectorField) (T : ScalarField) (b : VectorField) (r : ScalarField),
    F.IsProcess ρ v T b r →
      IsSecondLaw ρ (F.entropyField ρ T) v (F.heatFlux ρ T) T r

end Fluid

end PhysicsMath.FluidDynamics.HeatConducting
