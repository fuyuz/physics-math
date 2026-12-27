module

public import PhysicsMath.ClassicalMechanics.RigidBodies.Rotation

/-!
# Kinematics of a rigid body: the angular velocity

A rigid body moves as `x(t) = c(t) + R(t) X`: the reference point moves along `c`, the body is
turned by the rotation `R(t)`, and `X` is the position of a particle in the body. No law of motion
is used in this file.

The derivative of a family of rotations is `Ṙ p = ω × R p` with a unique vector `ω`, the angular
velocity. In the body frame `Ṙ p = R (Ω × p)` with `Ω = R⁻¹ ω`. Hence
`ẋ = ċ + ω × (x - c)`.

## Main results
- `deriv_rotation_apply`, `deriv_rotation_apply_body`: `Ṙ p = ω × R p = R (Ω × p)`
- `angularVelocity_unique`: `ω` is the only such vector
- `hasDerivAt_rigidMotion`: the velocity of a particle of the body

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §31
-/

@[expose] public section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace PhysicsMath.ClassicalMechanics.RigidBodies

open Kepler

/-- The **angular velocity** `ω` of the rotating frame `R` at the time `t`. -/
noncomputable def angularVelocity (R : ℝ → Space →L[ℝ] Space) (t : ℝ) : Space :=
  axial (deriv R t ∘L adjoint (R t))

/-- The **angular velocity in the body frame**, `Ω`. -/
noncomputable def bodyAngularVelocity (R : ℝ → Space →L[ℝ] Space) (t : ℝ) : Space :=
  axial (adjoint (R t) ∘L deriv R t)

variable {R : ℝ → Space →L[ℝ] Space} {s : Set ℝ} {t : ℝ}

/-- The derivative of `R p` for a fixed vector `p`. -/
theorem hasDerivAt_rotation_apply {R' : Space →L[ℝ] Space} (hd : HasDerivAt R R' t) (p : Space) :
    HasDerivAt (fun r => R r p) (R' p) t := by
  simpa using hd.clm_apply (hasDerivAt_const t p)

/-- Differentiating `⟪R a, R b⟫ = ⟪a, b⟫`. -/
theorem inner_deriv_rotation (hs : IsOpen s) (hR : ∀ r ∈ s, IsRotation (R r)) (ht : t ∈ s)
    {R' : Space →L[ℝ] Space} (hd : HasDerivAt R R' t) (a b : Space) :
    ⟪R' a, R t b⟫_ℝ = -⟪R t a, R' b⟫_ℝ := by
  have h := (hasDerivAt_rotation_apply hd a).inner ℝ (hasDerivAt_rotation_apply hd b)
  have hconst : HasDerivAt (fun r => ⟪R r a, R r b⟫_ℝ) 0 t :=
    (hasDerivAt_const t ⟪a, b⟫_ℝ).congr_of_eventuallyEq <| by
      filter_upwards [hs.mem_nhds ht] with r hr
      exact (hR r hr).inner_map a b
  linarith [h.unique hconst]

/-- **`Ṙ p = ω × R p`**: the derivative of a family of rotations is the cross product with the
angular velocity. -/
theorem deriv_rotation_apply (hs : IsOpen s) (hR : ∀ r ∈ s, IsRotation (R r)) (ht : t ∈ s)
    (hd : DifferentiableAt ℝ R t) (p : Space) :
    deriv R t p = cross (angularVelocity R t) (R t p) := by
  have hskew : ∀ a b, ⟪(deriv R t ∘L adjoint (R t)) a, b⟫_ℝ
      = -⟪a, (deriv R t ∘L adjoint (R t)) b⟫_ℝ := by
    intro a b
    have h := inner_deriv_rotation hs hR ht hd.hasDerivAt (adjoint (R t) a) (adjoint (R t) b)
    rwa [(hR t ht).apply_adjoint_apply, (hR t ht).apply_adjoint_apply] at h
  rw [angularVelocity, cross_axial hskew, comp_apply, (hR t ht).adjoint_apply_apply]

/-- **`Ṙ p = R (Ω × p)`**: the same in the body frame. -/
theorem deriv_rotation_apply_body (hs : IsOpen s) (hR : ∀ r ∈ s, IsRotation (R r)) (ht : t ∈ s)
    (hd : DifferentiableAt ℝ R t) (p : Space) :
    deriv R t p = R t (cross (bodyAngularVelocity R t) p) := by
  have hskew : ∀ a b, ⟪(adjoint (R t) ∘L deriv R t) a, b⟫_ℝ
      = -⟪a, (adjoint (R t) ∘L deriv R t) b⟫_ℝ := by
    intro a b
    have h := inner_deriv_rotation hs hR ht hd.hasDerivAt a b
    rw [comp_apply, comp_apply, adjoint_inner_left, adjoint_inner_right]
    exact h
  rw [bodyAngularVelocity, cross_axial hskew, comp_apply, (hR t ht).apply_adjoint_apply]

/-- The angular velocity is the only vector `ω` with `Ṙ p = ω × R p` for all `p`. -/
theorem angularVelocity_unique (hs : IsOpen s) (hR : ∀ r ∈ s, IsRotation (R r)) (ht : t ∈ s)
    (hd : DifferentiableAt ℝ R t) {w : Space} (hw : ∀ p, deriv R t p = cross w (R t p)) :
    w = angularVelocity R t := by
  refine eq_of_cross_eq fun a => ?_
  obtain ⟨p, rfl⟩ := (hR t ht).surjective a
  rw [← hw, deriv_rotation_apply hs hR ht hd]

/-- The angular velocity in the body frame is the only vector with `Ṙ p = R (Ω × p)`. -/
theorem bodyAngularVelocity_unique (hs : IsOpen s) (hR : ∀ r ∈ s, IsRotation (R r)) (ht : t ∈ s)
    (hd : DifferentiableAt ℝ R t) {w : Space} (hw : ∀ p, deriv R t p = R t (cross w p)) :
    w = bodyAngularVelocity R t := by
  refine eq_of_cross_eq fun p => (hR t ht).injective ?_
  rw [← hw, deriv_rotation_apply_body hs hR ht hd]

/-- `ω = R Ω`. -/
theorem angularVelocity_eq (hs : IsOpen s) (hR : ∀ r ∈ s, IsRotation (R r)) (ht : t ∈ s)
    (hd : DifferentiableAt ℝ R t) :
    angularVelocity R t = R t (bodyAngularVelocity R t) := by
  refine (angularVelocity_unique hs hR ht hd fun p => ?_).symm
  rw [← (hR t ht).map_cross, deriv_rotation_apply_body hs hR ht hd]

/-- **The velocity of a particle of a rigid body** is `ẋ = ċ + ω × (x - c)`. -/
theorem hasDerivAt_rigidMotion (hs : IsOpen s) (hR : ∀ r ∈ s, IsRotation (R r)) (ht : t ∈ s)
    (hd : DifferentiableAt ℝ R t) {c : ℝ → Space} {c' : Space} (hc : HasDerivAt c c' t)
    (X : Space) :
    HasDerivAt (fun r => c r + R r X)
      (c' + cross (angularVelocity R t) ((c t + R t X) - c t)) t := by
  rw [add_sub_cancel_left, ← deriv_rotation_apply hs hR ht hd]
  exact hc.add (hasDerivAt_rotation_apply hd.hasDerivAt X)

end PhysicsMath.ClassicalMechanics.RigidBodies
