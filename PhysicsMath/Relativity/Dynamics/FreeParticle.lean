module

public import PhysicsMath.ClassicalMechanics.Lagrangian.Symmetry.Energy
public import PhysicsMath.Relativity.Dynamics.Kinematics

/-!
# The Lagrangian of a free relativistic particle

A free particle of mass `m` is described by `L = -m c² √(1 - ‖v‖²/c²)`, for velocities below the
speed of light `c`.

This Lagrangian is an input that describes the system, not a new postulate. It is the natural
choice because its action is `-m c²` times the proper time of the particle (`ProperTime.lean`),
which is the same in all inertial frames, so that the action does not prefer any inertial frame. The factor `-m c²` is what gives the Newtonian kinetic energy for small
velocities (`NewtonianLimit.lean`). No uniqueness is claimed here: it is not proved that invariance
forces this Lagrangian.

The space `E` of positions and velocities is any real inner product space, and time is the time of
one inertial frame.

## Main definitions
- `freeParticle`: the Lagrangian, on the domain `‖v‖ < c`

## Main results
- `momentum_freeParticle`: the momentum is `γ m v`
- `energyFunction_freeParticle`: the energy is `γ m c²`
- `energyFunction_freeParticle_sq`: `E² = (‖p‖ c)² + (m c²)²`
- `energyFunction_freeParticle_zero`: the energy at rest is `m c²`

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §8, §9
-/

@[expose] public section

open scoped InnerProductSpace
open PhysicsMath.ClassicalMechanics

namespace PhysicsMath.Relativity.Dynamics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Lagrangian `L = -m c² √(1 - ‖v‖²/c²)` of a **free relativistic particle** of mass `m > 0`,
where `c > 0` is the speed of light. Its domain consists of the states slower than light. -/
noncomputable def freeParticle (m c : ℝ) (_hm : 0 < m) (hc : 0 < c) : Lagrangian E where
  toFun := fun _ _ v => kineticLagrangian m c v
  domain := {p | ‖p.2.2‖ < c}
  isOpen_domain := isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd))
    continuous_const
  contDiffOn :=
    (contDiffOn_kineticLagrangian m hc).comp contDiff_snd.snd.contDiffOn fun _ hp => hp

variable {m c : ℝ} {hm : 0 < m} {hc : 0 < c} {v : E}

/-- The momentum of the free particle is `γ m v`, seen as a covector. -/
theorem momentum_freeParticle (t : ℝ) (x : E) (hv : ‖v‖ < c) :
    (freeParticle m c hm hc).momentum t x v = innerSL ℝ (relativisticMomentum m c v) :=
  (hasFDerivAt_kineticLagrangian m hc hv).fderiv

/-- A free particle experiences no force. -/
theorem force_freeParticle (t : ℝ) (x v : E) : (freeParticle m c hm hc).force t x v = 0 :=
  fderiv_const_apply _

/-- **The energy of a free relativistic particle** is `γ m c²`. -/
theorem energyFunction_freeParticle (t : ℝ) (x : E) (hv : ‖v‖ < c) :
    (freeParticle m c hm hc).energyFunction t x v = gamma c v * m * c ^ 2 := by
  have h := one_sub_sq_div_pos hc hv
  have hr : √(1 - ‖v‖ ^ 2 / c ^ 2) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  rw [Lagrangian.energyFunction, momentum_freeParticle t x hv, innerSL_apply_apply,
    relativisticMomentum, real_inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [freeParticle, kineticLagrangian, gamma_eq]
  have hs := Real.sq_sqrt h.le
  generalize √(1 - ‖v‖ ^ 2 / c ^ 2) = r at hr hs ⊢
  have hv2 : ‖v‖ ^ 2 = c ^ 2 * (1 - r ^ 2) := by
    rw [hs]
    field_simp
    ring
  rw [hv2]
  field_simp
  ring

/-- **Energy–momentum relation** `E² = (‖p‖ c)² + (m c²)²` of the free particle. -/
theorem energyFunction_freeParticle_sq (t : ℝ) (x : E) (hv : ‖v‖ < c) :
    (freeParticle m c hm hc).energyFunction t x v ^ 2
      = (‖relativisticMomentum m c v‖ * c) ^ 2 + (m * c ^ 2) ^ 2 := by
  rw [energyFunction_freeParticle t x hv, energy_sq m hc hv]

/-- **Rest energy**: a particle at rest has the energy `m c²`. -/
theorem energyFunction_freeParticle_zero (t : ℝ) (x : E) :
    (freeParticle m c hm hc).energyFunction t x 0 = m * c ^ 2 := by
  rw [energyFunction_freeParticle t x (by simpa using hc), gamma_zero, one_mul]

end PhysicsMath.Relativity.Dynamics
