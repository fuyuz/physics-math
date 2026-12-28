module

public import PhysicsMath.ClassicalMechanics.RigidBodies.HeavyTop.Equations

/-!
# Example: a symmetric top of four particles

Four particles of unit mass at `(±1, 0, 1)` and `(0, ±1, 1)` with the fixed point at the origin:
a symmetric top with `I₁ = I₂ = 6`, `I₃ = 4` and `d = M g ρ = 4g e₃`. The upright rotation
`R(t)`, by the angle `W t` about the vertical, satisfies Newton's second law with internal forces
and a frictionless support. So the hypotheses of `isHeavyTop_iff_newton` can be satisfied.

## Physical assumptions
None beyond those of `HeavyTop/Equations.lean`.
-/

@[expose] public section

open Real Set ContinuousLinearMap
open scoped InnerProductSpace

namespace PhysicsMath.ClassicalMechanics.RigidBodies

open Mathematics

open Kepler

/-- The four particles of unit mass at `(±1, 0, 1)` and `(0, ±1, 1)`. -/
noncomputable def squareTop : Body (Fin 4) where
  mass := fun _ => 1
  mass_pos := fun _ => one_pos
  pos := ![unitVec 0 + unitVec 2, -unitVec 0 + unitVec 2, unitVec 1 + unitVec 2,
    -unitVec 1 + unitVec 2]

theorem weight_squareTop (g : ℝ) : weight squareTop g = (4 * g) • unitVec 2 := by
  simp only [weight, squareTop, Fin.sum_univ_four, one_smul, Matrix.cons_val]
  module

theorem inertia_squareTop_unit_two : squareTop.inertia (unitVec 2) = (4 : ℝ) • unitVec 2 := by
  rw [Body.inertia_apply]
  simp only [squareTop, Fin.sum_univ_four, one_smul, Matrix.cons_val]
  ext i
  fin_cases i <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      cross_apply_zero, cross_apply_one, cross_apply_two, PiLp.neg_apply] <;>
    simp
  norm_num

/-- The derivative of the rotation about the third axis by the angle `W t`. -/
theorem hasDerivAt_spinning (W t : ℝ) (p : Space) :
    HasDerivAt (fun r => axisRotation (unitVec 2) (W * r) p)
      (axisRotation (unitVec 2) (W * t) (cross (W • unitVec 2) p)) t := by
  have h := (hasDerivAt_axisRotation (unitVec 2) (W * t)).scomp t
    ((hasDerivAt_id t).const_mul W)
  refine (hasDerivAt_rotation_apply h p).congr_deriv ?_
  ext i
  fin_cases i <;> simp [axisRotation_apply, cross_apply_zero, cross_apply_one, cross_apply_two,
    EuclideanSpace.inner_single_left] <;> ring

/-- **The spinning upright top** satisfies the equations of the heavy top. -/
theorem isHeavyTop_squareTop_spinning (W g : ℝ) :
    IsHeavyTop squareTop.inertia (weight squareTop g) univ
      (bodyAngularVelocity fun t => axisRotation (unitVec 2) (W * t))
      (vertical fun t => axisRotation (unitVec 2) (W * t)) := by
  set R : ℝ → Space →L[ℝ] Space := fun t => axisRotation (unitVec 2) (W * t) with hR
  have hn : ‖unitVec 2‖ = 1 := by simp
  have hrot : ∀ t ∈ (univ : Set ℝ), IsRotation (R t) := fun t _ =>
    isRotation_axisRotation hn _
  have hsm : ContDiff ℝ 2 R := (contDiff_axisRotation _).comp (contDiff_const.mul contDiff_id)
  have hΩ : bodyAngularVelocity R = fun _ => W • unitVec 2 := by
    funext t
    have hd : DifferentiableAt ℝ R t := hsm.contDiffAt.differentiableAt two_ne_zero
    refine (bodyAngularVelocity_unique isOpen_univ hrot (mem_univ t) hd fun p => ?_).symm
    exact (hasDerivAt_rotation_apply hd.hasDerivAt p).unique (hasDerivAt_spinning W t p)
  have hΓ : vertical R = fun _ => unitVec 2 := by
    funext t
    have h : R t (unitVec 2) = unitVec 2 := axisRotation_axis hn _
    change adjoint (R t) (unitVec 2) = unitVec 2
    conv_lhs => arg 2; rw [← h]
    exact (hrot t (mem_univ t)).adjoint_apply_apply _
  rw [hΩ, hΓ, weight_squareTop]
  exact isHeavyTop_sleeping inertia_squareTop_unit_two _ _ _

/-- Hence this motion obeys Newton's second law with internal forces and a support that has no
torque about the fixed point. -/
theorem exists_newton_squareTop (W g : ℝ) :
    ∃ (S : ℝ → Fin 4 → Space) (f : ℝ → Fin 4 → Fin 4 → Space),
      (∀ t ∈ (univ : Set ℝ), ∀ i j, f t i j = -f t j i)
      ∧ (∀ t ∈ (univ : Set ℝ), ∀ i j, cross (axisRotation (unitVec 2) (W * t) (squareTop.pos i)
          - axisRotation (unitVec 2) (W * t) (squareTop.pos j)) (f t i j) = 0)
      ∧ (∀ t ∈ (univ : Set ℝ),
          ∑ i, cross (axisRotation (unitVec 2) (W * t) (squareTop.pos i)) (S t i) = 0)
      ∧ ∀ t ∈ (univ : Set ℝ), ∀ i,
          squareTop.mass i • deriv (deriv fun r => axisRotation (unitVec 2) (W * r)
              (squareTop.pos i)) t
            = -(squareTop.mass i * g) • unitVec 2 + S t i + ∑ j, f t i j :=
  (isHeavyTop_iff_newton isOpen_univ
    (((contDiff_axisRotation _).comp (contDiff_const.mul contDiff_id)).contDiffOn)
    fun _ _ => isRotation_axisRotation (by simp) _).1 (isHeavyTop_squareTop_spinning W g)

end PhysicsMath.ClassicalMechanics.RigidBodies
