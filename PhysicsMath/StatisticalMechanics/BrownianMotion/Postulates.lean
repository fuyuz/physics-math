module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.BrownianMotion.Basic

/-!
# The postulate of Brownian motion: the Langevin equation

A particle of mass `m` moving on a line in a fluid feels a friction force `-γv`, a random force, and
possibly an external force `F(t)`. The Langevin equation is, formally, `m dv = (-γv + F) dt + σ dW`.
No stochastic integral is needed: it is stated in integrated form, for each path separately,
`m v(t) = m v(0) - γ ∫₀ᵗ v + ∫₀ᵗ F + σ W(t)` and `x(t) = x(0) + ∫₀ᵗ v`.

The strength `σ` of the random force is not determined by the postulate. That equilibrium with a
fluid at temperature `T` forces `σ² = 2γT` is a theorem (`FluctuationDissipation.lean`).

## Physical assumptions
- `IsLangevinMotion`: the equation of motion, with a friction force that is linear in the velocity
  and has no memory.
- `IsRandomForce`: the integrated random force `W` is a Brownian motion. So it is Gaussian and has
  no memory: its increments over disjoint time intervals are independent.
- `Ensemble.independent`: the initial position and velocity are independent of the random force.

The mass, the friction coefficient `γ` and the external force are inputs that describe the system.
For a sphere in a viscous fluid, Stokes' formula gives `γ`; it is not derived here.

The postulates are satisfiable: see `Examples/Langevin.lean`.

Not covered: stochastic integrals (the equation is additive, so none is needed), noise whose
strength depends on the position, the derivation of `γ` and of the random force from the motion of
the molecules, and more than one dimension. For a bath of harmonic oscillators, friction with
memory, the random force and this equation as a limit are derived in `HeatBaths/`.

## References
- P. Langevin, *Sur la théorie du mouvement brownien*, C. R. Acad. Sci. Paris **146**, 530 (1908)
- G. E. Uhlenbeck, L. S. Ornstein, *On the theory of the Brownian motion*, Phys. Rev. **36**,
  823 (1930)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace PhysicsMath.StatisticalMechanics.BrownianMotion

/-- A Brownian particle: its mass, the friction coefficient of the fluid, and the strength of the
random force. -/
structure Particle where
  /-- The mass `m`. -/
  mass : ℝ
  /-- The friction coefficient `γ`: the friction force is `-γv`. -/
  friction : ℝ
  /-- The strength `σ` of the random force, whose integral over `[0, t]` is `σ W(t)`. -/
  noise : ℝ
  mass_pos : 0 < mass
  friction_pos : 0 < friction

/-- **The Langevin equation** in integrated form, for one path `w` of the random force and an
external force `F`: the change of the momentum is the integral of the friction force and of the
external force, plus the integral `σ w(t)` of the random force. -/
structure IsLangevinMotion (S : Particle) (F w x v : ℝ → ℝ) : Prop where
  /-- The velocity is continuous. -/
  continuous_velocity : ContinuousOn v (Ici 0)
  /-- The balance of momentum, `m v(t) = m v(0) - γ ∫₀ᵗ v + ∫₀ᵗ F + σ w(t)`. -/
  momentum : ∀ t, 0 ≤ t → S.mass * v t = S.mass * v 0 - S.friction * (∫ s in 0..t, v s)
    + (∫ s in 0..t, F s) + S.noise * w t
  /-- The position is the integral of the velocity. -/
  position : ∀ t, 0 ≤ t → x t = x 0 + ∫ s in 0..t, v s

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **The random force**: its integral is a Brownian motion. The other three conditions choose a
convenient version of the process: each `W t` is measurable, every path is continuous, and every
path starts at `0`. -/
structure IsRandomForce (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  /-- `W` is a Brownian motion: Gaussian, with independent increments of variance equal to the
  elapsed time, and with continuous paths. -/
  brownian : IsBrownianReal W P
  measurable : ∀ t, Measurable (W t)
  continuous : ∀ ω, Continuous (W · ω)
  start : ∀ ω, W 0 ω = 0

/-- **A statistical ensemble of Brownian particles**: a random force and random initial data that
are independent of it. -/
structure Ensemble (P : Measure Ω) where
  /-- The integral `W` of the random force, divided by its strength. -/
  force : ℝ≥0 → Ω → ℝ
  /-- The position at time `0`. -/
  initialPosition : Ω → ℝ
  /-- The velocity at time `0`. -/
  initialVelocity : Ω → ℝ
  isRandomForce : IsRandomForce force P
  aemeasurable_initialPosition : AEMeasurable initialPosition P
  aemeasurable_initialVelocity : AEMeasurable initialVelocity P
  /-- The initial data are independent of the whole history of the random force. -/
  independent : IndepFun (fun ω => (initialPosition ω, initialVelocity ω))
    (fun ω t => force t ω) P

end PhysicsMath.StatisticalMechanics.BrownianMotion
