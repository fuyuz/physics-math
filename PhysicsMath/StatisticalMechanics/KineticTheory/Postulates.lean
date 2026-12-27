module

public import PhysicsMath.StatisticalMechanics.KineticTheory.CollisionOperator
public import PhysicsMath.StatisticalMechanics.KineticTheory.Moments

/-!
# Postulates of kinetic theory

## Physical assumptions
A gas of equal particles is described by its density `f(t, x, v)` in space and velocity
(`PhaseDensity`). It moves under an external acceleration `g(t, x)`, which does not depend on the
velocity, and by collisions.

- **The Boltzmann equation** (`SolvesBoltzmann`):
  `∂_t f + v·∇_x f + g·∇_v f = Q(f, f)`, with `f ≥ 0`. It assumes that
  - the gas is **dilute**: the particles move freely almost all the time,
  - only **binary** collisions matter, they are **elastic**, and they happen at a point and in an
    instant (the two particles have the same `x` and `t` in `Q`),
  - the velocities of two particles **are uncorrelated before they collide** (molecular chaos,
    Boltzmann's Stoßzahlansatz). This singles out a direction of time.

  It is a **postulate here**. For hard spheres it has been derived from Newton's laws for the
  particles in the limit of a dilute gas (Boltzmann–Grad limit), for short times (O. E. Lanford,
  1975). That derivation is **not** done here.

- **The relaxation-time model** of Bhatnagar, Gross and Krook (`SolvesRelaxationTime`): the
  collisions are replaced by a relaxation to the local Maxwell distribution within a time `τ`,
  `∂_t f + v·∇_x f + g·∇_v f = (M_f - f)/τ`. It is a different, cruder assumption about the
  collisions, not a consequence of the Boltzmann equation.

The collision kernel `B` and the force `g` are inputs that describe the system.

The equations are stated pointwise. They are meaningful for differentiable `f` and absolutely
convergent collision integrals; the theorems state the regularity and decay that they use
(`HasGaussianDecay`, `HasGaussianLowerBound`).

## Not covered
- The existence of solutions.
- The derivation from the motion of the particles.
- Boundaries, several species, internal degrees of freedom, quantum statistics.
- Forces that depend on the velocity, such as the magnetic force.

## References
- L. Boltzmann, *Weitere Studien über das Wärmegleichgewicht unter Gasmolekülen*, Wiener Berichte
  **66** (1872) 275
- P. L. Bhatnagar, E. P. Gross, M. Krook, *A model for collision processes in gases*,
  Phys. Rev. **94** (1954) 511
- O. E. Lanford, *Time evolution of large classical systems*, Lecture Notes in Physics **38** (1975)
- C. Cercignani, R. Illner, M. Pulvirenti, *The Mathematical Theory of Dilute Gases*
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics

namespace PhysicsMath.StatisticalMechanics.KineticTheory

/-- The left side of a kinetic equation, `∂_t f + v_i ∂_i f + g_i ∂f/∂v_i`: the rate of change of
`f` along the free motion of a particle with the velocity `v` under the acceleration `g`. -/
noncomputable def transportTerm (g : VectorField) (f : PhaseDensity) (y : Event) (v : Velocity) :
    ℝ :=
  partialDeriv 0 (fun z => f z v) y + ∑ i, v i * partialDeriv i.succ (fun z => f z v) y
    + ∑ i, g y i * partialDeriv i (f y) v

/-- `f` changes along the free motion at the rate `C`, the effect of the collisions. This is the
common form of the kinetic equations below; it is not an assumption by itself. -/
def SatisfiesTransport (g : VectorField) (f C : PhaseDensity) : Prop :=
  ∀ y v, transportTerm g f y v = C y v

/-- **The Boltzmann equation** with the collision kernel `B` and the external acceleration `g`. -/
structure SolvesBoltzmann (B : Velocity → Velocity → ℝ) (g : VectorField) (f : PhaseDensity) :
    Prop where
  /-- A density of particles is not negative. -/
  nonneg : ∀ y v, 0 ≤ f y v
  /-- `∂_t f + v·∇_x f + g·∇_v f = Q(f, f)`. -/
  eq : SatisfiesTransport g f fun y v => collisionOperator B (f y) v

/-- **The relaxation-time model** of Bhatnagar, Gross and Krook with the relaxation time `τ`. -/
structure SolvesRelaxationTime (τ : ScalarField) (g : VectorField) (f : PhaseDensity) : Prop where
  /-- The relaxation time is positive. -/
  time_pos : ∀ y, 0 < τ y
  /-- A density of particles is not negative. -/
  nonneg : ∀ y v, 0 ≤ f y v
  /-- `∂_t f + v·∇_x f + g·∇_v f = (M_f - f)/τ`. -/
  eq : SatisfiesTransport g f fun y v => (localMaxwellian f y v - f y v) / τ y

end PhysicsMath.StatisticalMechanics.KineticTheory
