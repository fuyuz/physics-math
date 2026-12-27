module

public import Mathlib.Probability.Independence.Basic
public import PhysicsMath.StatisticalMechanics.BrownianMotion.Postulates

/-!
# The random force in several dimensions

A Brownian particle in `d` dimensions obeys the Langevin equation for each Cartesian component,
`m vᵢ(t) = m vᵢ(0) - γ ∫₀ᵗ vᵢ + ∫₀ᵗ Fᵢ(x) + σ Wᵢ(t)` and `xᵢ(t) = xᵢ(0) + ∫₀ᵗ vᵢ`. The only new
assumption is about the random force, which is now a vector: it is **isotropic**, its components are
independent Brownian motions with the same strength `σ`.

## Physical assumptions
- `IsVectorRandomForce`: each component of the integrated random force is a random force in the sense
  of the one-dimensional postulate (`IsRandomForce`), and the components are independent.
- `VectorEnsemble.independent`: the initial position and velocity are independent of the whole
  history of the random force.

The mass, the friction coefficient `γ`, the strength `σ` and the external force field are inputs that
describe the system. That the friction does not depend on the direction is built into the equation.

The postulates are satisfiable in every dimension (`Examples/VectorRandomForce.lean`), and for `d = 1`
they are the one-dimensional ones (`Basic.lean`).

Not covered: noise whose strength depends on the position (which needs Itô or Stratonovich calculus),
friction with memory or with a tensor `γ`, and the derivation of the friction and of the random force
from the motion of the molecules of the fluid.

## References
- P. Langevin, *Sur la théorie du mouvement brownien*, C. R. Acad. Sci. Paris **146**, 530 (1908)
- H. A. Kramers, *Brownian motion in a field of force and the diffusion model of chemical
  reactions*, Physica **7**, 284 (1940)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PhysicsMath.StatisticalMechanics.BrownianMotion

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}

/-- **The isotropic random force in `d` dimensions**: the components of its integral are independent
Brownian motions. -/
structure IsVectorRandomForce (W : ℝ≥0 → Ω → Fin d → ℝ) (P : Measure Ω) : Prop where
  /-- Each component is a random force on a line. -/
  component : ∀ i, IsRandomForce (fun t ω => W t ω i) P
  /-- The components of the random force are independent of each other. -/
  independent : iIndepFun (fun i ω t => W t ω i) P

/-- **A statistical ensemble of Brownian particles in `d` dimensions**: a random force and random
initial data that are independent of it. -/
structure VectorEnsemble (P : Measure Ω) (d : ℕ) where
  /-- The integral `W` of the random force, divided by its strength. -/
  force : ℝ≥0 → Ω → Fin d → ℝ
  /-- The position at time `0`. -/
  initialPosition : Ω → Fin d → ℝ
  /-- The velocity at time `0`. -/
  initialVelocity : Ω → Fin d → ℝ
  isRandomForce : IsVectorRandomForce force P
  aemeasurable_initialPosition : AEMeasurable initialPosition P
  aemeasurable_initialVelocity : AEMeasurable initialVelocity P
  /-- The initial data are independent of the whole history of the random force. -/
  independent : IndepFun (fun ω => (initialPosition ω, initialVelocity ω))
    (fun ω t => force t ω) P

end PhysicsMath.StatisticalMechanics.BrownianMotion
