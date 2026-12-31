module

public import Mathlib.Topology.Order.LeftRight
public import Mathlib.Topology.Instances.Real.Lemmas
public import PhysicsMath.Mathematics.SphereThree

/-!
# Postulates of the Lorentz gas

## Physical assumptions
A point particle moves in three-dimensional space among **fixed hard spheres** of radius `ε`,
whose centres form the set `C` (`IsBilliardMotion`). The spheres may overlap.

- The particle never enters the open ball around a centre.
- The velocity is constant between collisions: before and after every time the particle moves on
  a straight line for a while. At a time without contact the velocity does not change.
- At a collision with one sphere the momentum transfer is along the normal of the sphere (the
  sphere is smooth) and the kinetic energy is conserved (the sphere takes no energy).
- That the particle leaves the sphere afterwards is a theorem (`IsBilliardMotion.leaves`): it
  moves on for a while without entering the ball. It is assumed only at the end `T` of the
  interval, where the velocity is the one after the collision.
- At a simultaneous contact with two or more spheres only the conservation of energy is required.
  Such a motion need not be unique. In the limit that is studied here these events have
  probability tending to zero.

That the trajectory is continuous is a theorem (`IsBilliardMotion.continuousOn`), because the
particle moves on straight lines before and after every time. The law of reflection
`v' = v - 2 (v·n) n` is a theorem too (`IsBilliardMotion.reflection`).

The positions of the centres are not a postulate: they are the input that describes the system.
No assumption of molecular chaos is made anywhere.

## Not covered
- The nonlinear Boltzmann equation of a gas of many moving spheres (Lanford's theorem).
- Convergence for almost every configuration instead of the average over configurations
  (Boldrighini, Bunimovich and Sinai).
- Periodically placed spheres: there the limit is not the linear Boltzmann equation (Marklof and
  Strömbergsson).
- The diffusion limit for a fixed radius `ε`.
- Forces between the collisions.

## References
- G. Gallavotti, *Divergences and the approach to equilibrium in the Lorentz and the wind-tree
  models*, Phys. Rev. **185** (1969) 308
- H. Spohn, *The Lorentz process converges to a random flight process*, Commun. Math. Phys. **60**
  (1978) 277
- C. Boldrighini, L. A. Bunimovich, Y. G. Sinai, *On the Boltzmann equation for the Lorentz gas*,
  J. Stat. Phys. **32** (1983) 477
- J. Marklof, A. Strömbergsson, *The Boltzmann–Grad limit of the periodic Lorentz gas*,
  Ann. of Math. **174** (2011) 225
-/

@[expose] public section

open Set Filter PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.LorentzGas

/-- `w` is the velocity with which the particle arrives at the time `t`: shortly before `t` it
moves on a straight line with the velocity `w`. -/
def IsIncomingVelocity (x v : ℝ → Space3) (t : ℝ) (w : Space3) : Prop :=
  ∀ᶠ s in 𝓝[<] t, v s = w ∧ x s = x t + (s - t) • w

/-- **The motion of a point particle among fixed hard spheres** of radius `ε` with the centres
`C`, during the times `0 ≤ t ≤ T`. The velocity `v t` at a collision is the velocity after it. -/
structure IsBilliardMotion (ε : ℝ) (C : Set Space3) (T : ℝ) (x v : ℝ → Space3) : Prop where
  /-- The particle stays outside the open balls. -/
  outside : ∀ t ∈ Icc 0 T, ∀ c ∈ C, ε ^ 2 ≤ radiusSq (x t - c)
  /-- After every time the particle moves freely for a while. -/
  free_after : ∀ t ∈ Ico 0 T, ∀ᶠ s in 𝓝[≥] t, v s = v t ∧ x s = x t + (s - t) • v t
  /-- Before every time the particle moves freely for a while. -/
  free_before : ∀ t ∈ Ioc 0 T, ∃ w, IsIncomingVelocity x v t w
  /-- The velocity changes only at a contact with a sphere. -/
  velocity_of_no_contact : ∀ t ∈ Ioc 0 T, ∀ w, IsIncomingVelocity x v t w →
    (∀ c ∈ C, radiusSq (x t - c) ≠ ε ^ 2) → v t = w
  /-- At a contact with one sphere the momentum is transferred along its normal. -/
  momentum_transfer : ∀ t ∈ Ioc 0 T, ∀ w, IsIncomingVelocity x v t w → ∀ c ∈ C,
    radiusSq (x t - c) = ε ^ 2 → (∀ c' ∈ C, radiusSq (x t - c') = ε ^ 2 → c' = c) →
    ∃ κ : ℝ, v t - w = κ • (x t - c)
  /-- A collision conserves the kinetic energy of the particle. -/
  energy : ∀ t ∈ Ioc 0 T, ∀ w, IsIncomingVelocity x v t w → radiusSq (v t) = radiusSq w
  /-- At the end of the interval the velocity is the one after the collision: at a contact the
  particle does not move towards the centre. At earlier times this follows
  (`IsBilliardMotion.leaves`). -/
  leaves_end : 0 < T → ∀ c ∈ C, radiusSq (x T - c) = ε ^ 2 → 0 ≤ (x T - c) ⬝ᵥ v T

end PhysicsMath.StatisticalMechanics.LorentzGas
