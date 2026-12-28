module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PhysicsMath.Electromagnetism.Maxwell.Basic

/-!
# Postulate: stationary action for a massive vector field

The only physical postulate of this topic that goes beyond the algebra of the Lagrangian density:
a field realized in nature makes the action stationary. Here it is stated for one real vector field
`A` with the Lagrangian density `-¼ F_μν F^μν + ½ m² A_μ A^μ`, which is the quadratic part of the
electroweak Lagrangian density for each of the mass eigenstates `W¹`, `W²`, `Z`, `A`
(`Masses.lean`). The principle is stated through the change of the action, as for the
electromagnetic field.

## Inputs that are not derived
The Lagrangian density is an input. It is the quadratic approximation around the vacuum: the
interactions of the gauge bosons with each other and with the other fields are left out.

## Physical assumptions
- The principle of stationary action for `procaLagrangian`, stated as `IsProcaStationary`.

## Main definitions
- `procaLagrangian m A`
- `IsProcaStationary m A`

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §20.1
-/

@[expose] public section

open MeasureTheory PhysicsMath.SpaceTime.Minkowski PhysicsMath.Electromagnetism.Maxwell
open scoped ContDiff

namespace PhysicsMath.ParticlePhysics.Electroweak

/-- The Lagrangian density `-¼ F_μν F^μν + ½ m² A_μ A^μ` of a real vector field of mass `m`. -/
noncomputable def procaLagrangian (m : ℝ) (A : Potential) (x : FourVector) : ℝ :=
  lagrangianDensity A 0 x + m ^ 2 / 2 * ∑ μ, metricSign μ * A x μ ^ 2

/-- **Principle of stationary action** for a massive vector field: for every smooth compactly
supported variation `a`, the derivative of `ε ↦ ∫ (ℒ(A + ε a) - ℒ(A)) d⁴x` at `ε = 0` is zero. -/
structure IsProcaStationary (m : ℝ) (A : Potential) : Prop where
  /-- The field is twice continuously differentiable. -/
  contDiff : ContDiff ℝ 2 A
  /-- The action is stationary. -/
  stationary : ∀ a : Potential, ContDiff ℝ ∞ a → HasCompactSupport a →
    HasDerivAt (fun ε : ℝ => ∫ x, (procaLagrangian m (A + ε • a) x - procaLagrangian m A x))
      0 0

end PhysicsMath.ParticlePhysics.Electroweak
