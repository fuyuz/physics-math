module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import PhysicsMath.ClassicalMechanics.RigidBodies.Rotation
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Newton's equation in a rotating frame

A frame turns with the constant angular velocity `Ω = ω n` about the axis `n`. A particle with the
acceleration `a` in a frame at rest has in it the position `r(t) = R_n(-ωt) x(t)`, and

`r'' = R_n(-ωt) a - 2Ω × r' - Ω × (Ω × r)`:

the force, the **Coriolis acceleration** and the **centrifugal acceleration**.

## Physical assumptions
Newton's second law in an inertial frame, `x'' = a = F/m`. The rest is kinematics. The constant
angular velocity is an input (for the earth an approximation).

## Main definitions
- `IsRotatingMotion Ω a r w`: `r' = w`, `w' = a - 2Ω × w - Ω × (Ω × r)`
- `centrifugalPotential`, `jacobiIntegral`

## Main results
- `isRotatingMotion_of_inertial`: the equation in the rotating frame
- `hasGradientAt_centrifugalPotential`: the centrifugal acceleration has the potential `-|Ω × r|²/2`
- `jacobiIntegral_eq`: for a force with the potential `V` (at rest in the rotating frame),
  **Jacobi's integral** `|r'|²/2 + V - |Ω × r|²/2` is constant

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §39
-/

@[expose] public section

open Real PhysicsMath.ClassicalMechanics.Kepler PhysicsMath.ClassicalMechanics.RigidBodies
open scoped InnerProductSpace

namespace PhysicsMath.ClassicalMechanics.RotatingFrames

/-- A motion seen in a frame with the constant angular velocity `Ω`: position `r`, velocity `w`,
and `a` the force per mass in the components of this frame. -/
structure IsRotatingMotion (Ω : Space) (a r w : ℝ → Space) : Prop where
  /-- `w` is the velocity. -/
  hasDerivAt_position : ∀ t, HasDerivAt r (w t) t
  /-- The equation of motion with the Coriolis and the centrifugal acceleration. -/
  hasDerivAt_velocity : ∀ t, HasDerivAt w
    (a t - (2 : ℝ) • cross Ω (w t) - cross Ω (cross Ω (r t))) t

/-- `d/dθ R_n(θ) b = n × R_n(θ) b`. -/
theorem hasDerivAt_axisRotation_apply {n : Space} (hn : ‖n‖ = 1) (θ : ℝ) (b : Space) :
    HasDerivAt (fun θ => axisRotation n θ b) (cross n (axisRotation n θ b)) θ := by
  refine ((hasDerivAt_axisRotation n θ).clm_apply (hasDerivAt_const θ b)).congr_deriv ?_
  have h : cross n (cross n b) = ⟪n, b⟫_ℝ • n - b := by
    rw [cross_cross, real_inner_self_eq_norm_sq, hn, one_pow, one_smul]
  simp only [map_zero, add_zero, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, crossL_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, axisRotation_apply, cross_add_right, cross_smul_right, cross_self,
    smul_zero, h]
  module

/-- **Newton's equation in the rotating frame**: a particle with `x'' = a` in the frame at rest has
the coordinates `r = R_n(-ωt) x`, which obey `r'' = R a - 2Ω × r' - Ω × (Ω × r)` with
`Ω = ω n`. -/
theorem isRotatingMotion_of_inertial {n : Space} (hn : ‖n‖ = 1) (ω : ℝ) {x v a : ℝ → Space}
    (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (a t) t) :
    IsRotatingMotion (ω • n) (fun t => axisRotation n (-(ω * t)) (a t))
      (fun t => axisRotation n (-(ω * t)) (x t))
      (fun t => axisRotation n (-(ω * t)) (v t)
        - cross (ω • n) (axisRotation n (-(ω * t)) (x t))) := by
  have key : ∀ (y : ℝ → Space) (y' : Space) (t : ℝ), HasDerivAt y y' t →
      HasDerivAt (fun s => axisRotation n (-(ω * s)) (y s))
        (axisRotation n (-(ω * t)) y' - cross (ω • n) (axisRotation n (-(ω * t)) (y t))) t := by
    intro y y' t hy
    have hθ : HasDerivAt (fun s => -(ω * s)) (-ω) t := by
      simpa using ((hasDerivAt_id' t).const_mul ω).fun_neg
    have hR := (hasDerivAt_axisRotation n (-(ω * t))).scomp t hθ
    have h := hR.clm_apply hy
    refine h.congr_deriv ?_
    have e := (hasDerivAt_axisRotation n (-(ω * t))).clm_apply
      (hasDerivAt_const (-(ω * t)) (y t))
    rw [map_zero, add_zero] at e
    have e' := e.unique (hasDerivAt_axisRotation_apply hn _ (y t))
    rw [smul_apply, e', Function.comp_apply, cross_smul_left]
    module
  refine ⟨fun t => key x _ t (hx t), fun t => ?_⟩
  have h2 := (crossL (ω • n)).hasFDerivAt.comp_hasDerivAt t (key x _ t (hx t))
  refine ((key v _ t (hv t)).sub h2).congr_deriv ?_
  have e : cross (ω • n) (axisRotation n (-(ω * t)) (v t))
      = cross (ω • n) (axisRotation n (-(ω * t)) (v t)
          - cross (ω • n) (axisRotation n (-(ω * t)) (x t)))
        + cross (ω • n) (cross (ω • n) (axisRotation n (-(ω * t)) (x t))) := by
    rw [← cross_add_right, sub_add_cancel]
  simp only [crossL_apply]
  rw [e]
  module

/-- The potential `-|Ω × r|²/2` of the centrifugal acceleration, per mass. -/
noncomputable def centrifugalPotential (Ω r : Space) : ℝ := -(‖cross Ω r‖ ^ 2 / 2)

/-- The gradient of `-|Ω × r|²/2` is `Ω × (Ω × r)`, minus the centrifugal acceleration. -/
theorem hasGradientAt_centrifugalPotential (Ω r : Space) :
    HasGradientAt (centrifugalPotential Ω) (cross Ω (cross Ω r)) r := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (((crossL Ω).hasFDerivAt (x := r)).norm_sq.const_smul (2 : ℝ)⁻¹).fun_neg
  have e : centrifugalPotential Ω = fun y => -((2 : ℝ)⁻¹ • ‖crossL Ω y‖ ^ 2) := by
    funext y
    rw [centrifugalPotential, crossL_apply, smul_eq_mul, div_eq_inv_mul]
  rw [e]
  refine h.congr_fderiv (ContinuousLinearMap.ext fun z => ?_)
  simp only [neg_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    crossL_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  rw [inv_mul_cancel_left₀ two_ne_zero, real_inner_comm, inner_cross_left, inner_cross_cycle,
    RigidBodies.cross_anticomm (cross Ω r), inner_neg_right, neg_neg, real_inner_comm]

/-- **Jacobi's integral** `|r'|²/2 + V(r) - |Ω × r|²/2`. -/
noncomputable def jacobiIntegral (Ω : Space) (V : Space → ℝ) (r w : ℝ → Space) (t : ℝ) : ℝ :=
  ‖w t‖ ^ 2 / 2 + V (r t) + centrifugalPotential Ω (r t)

/-- **Jacobi's integral is constant** for a force `-∇V` that is at rest in the rotating frame.
The Coriolis acceleration does no work. -/
theorem jacobiIntegral_eq {Ω : Space} {V : Space → ℝ} {F : Space → Space} {r w : ℝ → Space}
    (h : IsRotatingMotion Ω (fun t => F (r t)) r w)
    (hV : ∀ t, HasGradientAt V (-F (r t)) (r t)) (t s : ℝ) :
    jacobiIntegral Ω V r w t = jacobiIntegral Ω V r w s := by
  have hd : ∀ t, HasDerivAt (jacobiIntegral Ω V r w) 0 t := fun t => by
    have h1 := ((h.hasDerivAt_velocity t).norm_sq).div_const 2
    have h2 := (hV t).hasFDerivAt.comp_hasDerivAt t (h.hasDerivAt_position t)
    have h3 := (hasGradientAt_centrifugalPotential Ω (r t)).hasFDerivAt.comp_hasDerivAt t
      (h.hasDerivAt_position t)
    refine ((h1.add h2).add h3).congr_deriv ?_
    have cor : ⟪w t, cross Ω (w t)⟫_ℝ = 0 := by
      rw [inner_cross_cycle, RigidBodies.cross_self, inner_zero_right]
    simp only [InnerProductSpace.toDual_apply_apply, inner_sub_right, real_inner_smul_right, cor,
      inner_neg_left]
    rw [real_inner_comm (F (r t)), real_inner_comm (cross Ω (cross Ω (r t)))]
    ring
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t s

end PhysicsMath.ClassicalMechanics.RotatingFrames
