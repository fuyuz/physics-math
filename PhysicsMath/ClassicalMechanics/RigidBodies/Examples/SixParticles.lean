module

public import PhysicsMath.ClassicalMechanics.RigidBodies.TennisRacket

/-!
# Example: six particles

Six particles of unit mass at `±3 e₀`, `±2 e₁` and `±e₂`. Its centre of mass is the origin of the
body coordinates, the coordinate axes are its principal axes and its principal moments of inertia
`10 < 20 < 26` are different. Without forces, the uniform rotation about the axis of the largest
moment, while the centre of mass moves uniformly, satisfies the principle of stationary action for a
rigid body, so the postulate can be satisfied by a moving body. The rotation about the middle axis
is unstable.

## Physical assumptions
- The principle of stationary action for a rigid body, `IsStationaryRigidOn` (from
  `RigidBodies/Postulates.lean`).

The system itself is an input: six particles without potential energy.

## Main results
- `isStationaryRigidOn_sixParticles`: a moving and rotating body satisfies the postulate
- `unstable_sixParticles`: the tennis racket effect for this body
-/

@[expose] public section

open ContinuousLinearMap Real Set
open scoped ContDiff InnerProductSpace

namespace PhysicsMath.ClassicalMechanics.RigidBodies

open Mathematics

open Kepler

/-- Six particles of unit mass on the coordinate axes, at the distances `3`, `2` and `1` from the
origin. -/
noncomputable def sixParticles : Body (Fin 3 × Bool) where
  mass _ := 1
  mass_pos _ := one_pos
  pos p := (if p.2 then 1 else -1 : ℝ) • (![3, 2, 1] p.1 : ℝ) • unitVec p.1

/-- The origin is the centre of mass. -/
theorem isCentered_sixParticles : sixParticles.IsCentered := by
  change ∑ p : Fin 3 × Bool, (1 : ℝ) • sixParticles.pos p = 0
  simp [sixParticles, Fintype.sum_prod_type]

/-- The coordinate axes are principal axes with the moments `10`, `20` and `26`. -/
theorem hasPrincipalMoments_sixParticles :
    HasPrincipalMoments sixParticles.inertia ![10, 20, 26] := by
  intro k
  rw [Body.inertia_apply]
  change ∑ p : Fin 3 × Bool, (1 : ℝ) • cross (sixParticles.pos p)
    (cross (unitVec k) (sixParticles.pos p)) = _
  simp only [one_smul, sixParticles, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
  ext i
  fin_cases k <;> fin_cases i <;>
    simp [cross_apply_zero, cross_apply_one, cross_apply_two] <;> norm_num

/-- A rotation about an axis turns `n × p` into the derivative of its action on `p`. -/
theorem hasDerivAt_axisRotation_mul {n : Space} (hn : ‖n‖ = 1) (w t : ℝ) (p : Space) :
    HasDerivAt (fun r => axisRotation n (w * r) p)
      (axisRotation n (w * t) (cross (w • n) p)) t := by
  have hθ : HasDerivAt (fun r => w * r) w t := by
    simpa using (hasDerivAt_id t).const_mul w
  have h := hasDerivAt_rotation_apply
    ((hasDerivAt_axisRotation n (w * t)).scomp t hθ) p
  refine h.congr_deriv ?_
  have h1 : ⟪n, cross n p⟫_ℝ = 0 := by
    rw [← inner_cross_left, cross_self, inner_zero_left]
  have h2 : cross n (cross n p) = ⟪n, p⟫_ℝ • n - p := by
    rw [cross_cross, real_inner_self_eq_norm_sq, hn, one_pow, one_smul]
  rw [cross_smul_left, map_smul, axisRotation_apply n (w * t) (cross n p), h1, h2]
  simp only [FunLike.coe_smul, Pi.smul_apply, add_apply, coe_id', id_eq, crossL_apply,
    smulRight_apply, innerSL_apply_apply]
  module

/-- **The postulate can be satisfied by a moving body**: the six particles rotate uniformly about
the axis of the largest moment of inertia while the centre of mass moves uniformly. -/
theorem isStationaryRigidOn_sixParticles (v : Space) (w : ℝ) :
    IsStationaryRigidOn sixParticles
      (particleLagrangian sixParticles (fun _ => 0) univ isOpen_univ contDiffOn_const) univ
      (fun t => t • v) (fun t => axisRotation (unitVec 2) (w * t)) := by
  have hn : ‖unitVec 2‖ = 1 := by simp
  have hrot : ∀ t : ℝ, IsRotation (axisRotation (unitVec 2) (w * t)) := fun t =>
    isRotation_axisRotation hn _
  have hR : ContDiff ℝ 2 fun t => axisRotation (unitVec 2) (w * t) :=
    (contDiff_axisRotation (unitVec 2)).comp (contDiff_const.mul contDiff_id)
  have hΩ : ∀ t, bodyAngularVelocity (fun t => axisRotation (unitVec 2) (w * t)) t
      = w • unitVec 2 := by
    intro t
    refine (bodyAngularVelocity_unique isOpen_univ (fun r _ => hrot r) (mem_univ t)
      ((hR.differentiable two_ne_zero) t) fun p => ?_).symm
    have h1 := hasDerivAt_rotation_apply ((hR.differentiable two_ne_zero) t).hasDerivAt p
    exact h1.unique (hasDerivAt_axisRotation_mul hn w t p)
  refine (isStationaryRigidOn_iff_euler isCentered_sixParticles).2
    ⟨isOpen_univ, (contDiff_id.smul contDiff_const).contDiffOn, hR.contDiffOn,
      fun t _ => hrot t, fun _ _ => mem_univ _, fun t _ => ?_⟩
  have hF : ∀ (x : Fin 3 × Bool → Space) i, particleForce (fun _ => 0) x i = 0 := fun x i => by
    simp [particleForce]
  have hN : ∀ x, torque sixParticles (fun t => axisRotation (unitVec 2) (w * t))
      (particleForce (fun _ => 0) x) t = 0 := fun x =>
    Finset.sum_eq_zero fun i _ => by rw [hF, cross_zero_right]
  have hc : deriv (fun t : ℝ => t • v) = fun _ => v := funext fun r => by
    simpa using ((hasDerivAt_id r).smul_const v).deriv
  refine ⟨?_, ?_⟩
  · rw [hc, deriv_const, smul_zero]
    exact (Finset.sum_eq_zero fun i _ => hF _ i).symm
  · rw [funext hΩ, deriv_const, hN, map_zero, map_zero, zero_add,
      map_smul, hasPrincipalMoments_sixParticles 2, cross_smul_left, cross_smul_right,
      cross_smul_right, cross_self, smul_zero, smul_zero, smul_zero]

/-- **The tennis racket effect** for the six particles: the rotation about the middle axis is
unstable. -/
theorem unstable_sixParticles {w δ : ℝ} (hw : w ≠ 0) (hδ : 0 < δ) :
    ∃ Ω : ℝ → Space, IsFreeRotation sixParticles.inertia univ Ω ∧ ‖Ω 0 - w • unitVec 1‖ < δ
      ∧ ∃ t, 0 < t ∧ ‖Ω t - (-w) • unitVec 1‖ < δ :=
  unstable_middle_axis hasPrincipalMoments_sixParticles (by simp) (by simp; norm_num)
    (by simp; norm_num) hw hδ

end PhysicsMath.ClassicalMechanics.RigidBodies
