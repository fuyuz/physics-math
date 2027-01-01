module

public import PhysicsMath.QuantumMechanics.Channels.Postulates

/-!
# The postulate of an evolution without memory

An open system is one that interacts with its surroundings. Its state at the time `t ≥ 0` is
`f t ρ` if it was `ρ` at the time `0`. The evolution has no memory if the change from a time on
depends only on the state at that time, and not on the time itself or the earlier history.

## Physical assumptions
- **Every `f t` is a physical operation** (`physical`), see
  `PhysicsMath.QuantumMechanics.Channels.IsPhysicalOperation`: waiting is something that can be
  done to a system, also if it is a part of a larger one.
- **No memory** (`semigroup`): waiting `s + t` is waiting `t` and then, from the state reached,
  waiting `s`. The same maps apply at all times, so the surroundings do not change.
- **Continuity at the start** (`continuous_zero`): `f t ρ → ρ` for `t → 0`. It includes
  `f 0 = id`.

Linearity, the Kraus form, continuity at later times and a differential equation all follow.
Unitarity and reversibility are not assumed. The description of a particular system, that is, its
generator, is an input and not a postulate.

That the assumptions can be satisfied, also by irreversible evolutions, is shown in
`isMemorylessEvolution_lindbladEvolution` (`LindbladForm.lean`) and in
`Examples/SpontaneousEmission.lean`; that complete positivity does not follow from the rest in
`RotationBound.lean`, and that continuity does not in `Examples/Independence.lean`.

## Restrictions
Finite dimensions. Systems whose surroundings change in time, and systems that start correlated
with their surroundings, are **not covered**.

## References
- G. Lindblad, *On the generators of quantum dynamical semigroups*, Commun. Math. Phys. 48, 119
  (1976)
- V. Gorini, A. Kossakowski, E. C. G. Sudarshan, *Completely positive dynamical semigroups of
  N-level systems*, J. Math. Phys. 17, 821 (1976)
- H.-P. Breuer, F. Petruccione, *The Theory of Open Quantum Systems* (2002), §3.2
-/

@[expose] public section

open Filter
open scoped Topology NNReal

namespace PhysicsMath.QuantumMechanics.OpenSystems

open MixedStates Channels

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]

/-- **An evolution without memory** of a finite-dimensional system. -/
structure IsMemorylessEvolution (f : ℝ≥0 → DensityOperator H → DensityOperator H) : Prop where
  /-- Waiting for the time `t` is a physical operation. -/
  physical : ∀ t, IsPhysicalOperation (f t)
  /-- No memory: after the time `t` the system evolves as if it started in the state reached. -/
  semigroup : ∀ s t ρ, f (s + t) ρ = f s (f t ρ)
  /-- The state tends to the initial one for short times, and equals it at the time `0`. -/
  continuous_zero : ∀ ρ, Tendsto (fun t => (f t ρ).op) (𝓝 0) (𝓝 ρ.op)

end PhysicsMath.QuantumMechanics.OpenSystems
