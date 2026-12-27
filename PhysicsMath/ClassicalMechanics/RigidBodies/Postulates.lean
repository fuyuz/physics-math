module

public import PhysicsMath.ClassicalMechanics.RigidBodies.Particles

/-!
# Postulate: the principle of stationary action for a rigid body

A rigid body is a system of particles that can only move as `x i = c + R (X i)`, with a point `c`
and a rotation `R`. Its path is realized in nature if the action of the particles,
`∫ (∑ i, m i ‖ẋ i‖²/2 - U(x)) dt`, is stationary under all variations **that are rigid motions**.

The principle of stationary action for unconstrained particles, `Lagrangian.IsStationaryOn`, does
not cover this. It asks the action to be stationary under all variations of all particles, and so it
implies `m i ẍ i = -∇_i U` for each particle. A rigid body does not satisfy these equations: the
forces that keep the distances of its particles fixed are not part of `U`. Instead of modelling
these forces, the postulate restricts the variations to those that respect the constraint. This is
Hamilton's principle for a holonomic constraint.
`RigidBodies/Newton.lean` shows that Newton's second law with internal forces along the lines
between the particles leads to the same equations of motion, so the postulate is consistent with Newtonian
mechanics.

A variation of the rigid motion `(c, R)` is `(c + ε η, Q ε R)` with a smooth vector `η` and a
smooth family `Q ε t` of rotations, `Q 0 t = 1`, which leave the end points fixed: `η = 0` and
`Q ε t = 1` at `t = a` and `t = b`. Apart from that, the principle has the same form as
`IsStationaryOn`.

## Physical assumptions
- The principle of stationary action for a rigid body, stated as `IsStationaryRigidOn`.

Not covered: continuous distributions of mass, constraints other than rigidity, friction.

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §31–§34
- H. Goldstein, C. Poole, J. Safko, *Classical Mechanics*, §2.4, ch. 4, 5
-/

@[expose] public section

open Set
open scoped ContDiff

namespace PhysicsMath.ClassicalMechanics.RigidBodies

variable {ι : Type*} [Fintype ι]

/-- **Principle of stationary action for a rigid body** on an open set `s` of times: during `s` the
rigid motion `x i = c + R (X i)` stays in the domain of `L` and makes the action of `L` stationary
under all variations by rigid motions that vanish at the end points. -/
structure IsStationaryRigidOn (B : Body ι) (L : Lagrangian (ι → Space)) (s : Set ℝ)
    (c : ℝ → Space) (R : ℝ → Space →L[ℝ] Space) : Prop where
  /-- The set of times is open. -/
  isOpen : IsOpen s
  /-- During `s` the reference point moves twice continuously differentiably. -/
  contDiffOn_position : ContDiffOn ℝ 2 c s
  /-- During `s` the orientation is twice continuously differentiable. -/
  contDiffOn_rotation : ContDiffOn ℝ 2 R s
  /-- The body is turned by a rotation. -/
  isRotation : ∀ t ∈ s, IsRotation (R t)
  /-- At every time in `s` the state of the particles is one that `L` describes. -/
  mem_domain : ∀ t ∈ s, (t, rigidPath B c R t, deriv (rigidPath B c R) t) ∈ L.domain
  stationary : ∀ a b : ℝ, a < b → Icc a b ⊆ s →
    ∀ η : ℝ → Space, ContDiff ℝ ∞ η → η a = 0 → η b = 0 →
    ∀ Q : ℝ → ℝ → Space →L[ℝ] Space, ContDiff ℝ ∞ (Function.uncurry Q) →
      (∀ ε t, IsRotation (Q ε t)) → (∀ t, Q 0 t = ContinuousLinearMap.id ℝ Space) →
      (∀ ε, Q ε a = ContinuousLinearMap.id ℝ Space) →
      (∀ ε, Q ε b = ContinuousLinearMap.id ℝ Space) →
    HasDerivAt (fun ε : ℝ => L.action a b fun t i => c t + ε • η t + Q ε t (R t (B.pos i))) 0 0

end PhysicsMath.ClassicalMechanics.RigidBodies
