module

public import PhysicsMath.ClassicalMechanics.RigidBodies.EquationsOfMotion

/-!
# The equations of motion of a rigid body from Newton's second law

Newton's mechanics does not restrict variations. It describes a rigid body by particles with
`m i ẍ i = F i + ∑ j, f i j`, where `F i` is an external force and `f i j` the internal force of the
particle `j` on the particle `i`, which keeps their distance fixed. If the internal forces are equal
and opposite, `f i j = -f j i`, and act along the line between the particles, then they cancel in
the total force and in the total torque, and the motion obeys `M c̈ = F` and `dL/dt = N`. These are
the equations that the principle of stationary action for a rigid body gives
(`RigidBodies/EquationsOfMotion.lean`), so its postulate is consistent with Newtonian mechanics.

## Physical assumptions
- Newton's second law for each particle, with internal forces that are equal, opposite and along the
  line between the particles (Newton's third law in its strong form). They are hypotheses of the
  theorems, not postulates.

## Main results
- `equations_of_newton`: `M c̈ = ∑ F` and `dL/dt = ∑ r × F`
- `isStationaryRigidOn_of_newton`: for forces of a potential, such a motion satisfies the principle
  of stationary action for a rigid body

## References
- H. Goldstein, C. Poole, J. Safko, *Classical Mechanics*, §1.2
-/

@[expose] public section

open ContinuousLinearMap Set

open PhysicsMath.Mathematics

namespace PhysicsMath.ClassicalMechanics.RigidBodies

open Kepler Lagrangian

variable {ι : Type*} [Fintype ι] {B : Body ι} {c : ℝ → Space} {R : ℝ → Space →L[ℝ] Space}
  {s : Set ℝ}

/-- The acceleration of a particle of a rigid motion is `c̈ + R̈ X`. -/
theorem deriv_deriv_rigidPath (hs : IsOpen s) (hc : ContDiffOn ℝ 2 c s)
    (hR : ContDiffOn ℝ 2 R s) {t : ℝ} (ht : t ∈ s) (i : ι) :
    deriv (deriv (rigidPath B c R)) t i
      = deriv (deriv c) t + deriv (deriv R) t (B.pos i) := by
  have hv : deriv (rigidPath B c R) =ᶠ[nhds t]
      fun r i => deriv c r + deriv R r (B.pos i) := by
    filter_upwards [hs.mem_nhds ht] with r hr
    exact (hasDerivAt_rigidPath hs hc hR hr).deriv
  have h : HasDerivAt (fun r i => deriv c r + deriv R r (B.pos i))
      (fun i => deriv (deriv c) t + deriv (deriv R) t (B.pos i)) t :=
    hasDerivAt_pi.2 fun i =>
      (differentiableAt_deriv_of_contDiffOn hs hc ht).hasDerivAt.add
        (hasDerivAt_arm_velocity hs hR ht (B.pos i))
  exact congrFun (h.congr_of_eventuallyEq hv).deriv i

/-- **Newton's second law with central internal forces** implies `M c̈ = ∑ i, F i` and
`dL/dt = ∑ i, r i × F i` for a rigid motion. -/
theorem equations_of_newton (hB : B.IsCentered) (hs : IsOpen s) (hc : ContDiffOn ℝ 2 c s)
    (hR : ContDiffOn ℝ 2 R s) (F : ℝ → ι → Space) (f : ℝ → ι → ι → Space)
    (hanti : ∀ t ∈ s, ∀ i j, f t i j = -f t j i)
    (hline : ∀ t ∈ s, ∀ i j, cross (rigidPath B c R t i - rigidPath B c R t j) (f t i j) = 0)
    (hnewton : ∀ t ∈ s, ∀ i,
      B.mass i • deriv (deriv (rigidPath B c R)) t i = F t i + ∑ j, f t i j)
    {t : ℝ} (ht : t ∈ s) :
    B.totalMass • deriv (deriv c) t = ∑ i, F t i
      ∧ HasDerivAt (spin B R) (torque B R (F t) t) t := by
  have hn : ∀ i, B.mass i • (deriv (deriv c) t + deriv (deriv R) t (B.pos i))
      = F t i + ∑ j, f t i j := fun i => by
    rw [← deriv_deriv_rigidPath hs hc hR ht]
    exact hnewton t ht i
  -- a sum that changes sign when `i` and `j` are exchanged vanishes
  have hzero : ∀ g : ι → ι → Space, (∀ i j, g i j = -g j i) → ∑ i, ∑ j, g i j = 0 := by
    intro g hg
    have h : ∑ i, ∑ j, g i j = -∑ i, ∑ j, g i j := by
      conv_lhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hg j i
    have h2 : (2 : ℝ) • ∑ i, ∑ j, g i j = 0 := by
      rw [two_smul]
      nth_rewrite 2 [h]
      exact add_neg_cancel _
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  -- the sums of `m R̈ X` vanish for the centre of mass
  have hcm := sum_mass_smul_apply hB (deriv (deriv R) t)
  constructor
  · have h := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hn i
    simp only [smul_add, Finset.sum_add_distrib, hcm, add_zero] at h
    rw [hzero _ (hanti t ht), add_zero] at h
    rw [Body.totalMass, Finset.sum_smul]
    exact h
  · refine (hasDerivAt_spin (B := B) hs hR ht).congr_deriv ?_
    have hint : ∑ i, ∑ j, cross (R t (B.pos i)) (f t i j) = 0 := by
      refine hzero _ fun i j => ?_
      have h := hline t ht i j
      have hr : rigidPath B c R t i - rigidPath B c R t j = R t (B.pos i) - R t (B.pos j) :=
        add_sub_add_left_eq_sub _ _ _
      rw [hr, ← crossL_apply, map_sub, sub_apply, sub_eq_zero] at h
      simp only [crossL_apply] at h
      rw [h, hanti t ht i j, ← crossL_apply, map_neg, crossL_apply]
    have harm : ∑ i, B.mass i • cross (R t (B.pos i)) (deriv (deriv c) t) = 0 := by
      have h : ∑ i, B.mass i • cross (R t (B.pos i)) (deriv (deriv c) t)
          = cross (∑ i, B.mass i • R t (B.pos i)) (deriv (deriv c) t) := by
        simp only [cross_sum_left, cross_smul_left]
      rw [h, sum_mass_smul_apply hB, cross_zero_left]
    have h := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) =>
      congrArg (cross (R t (B.pos i))) (hn i)
    simp only [cross_smul_right, cross_add_right, cross_sum_right, smul_add,
      Finset.sum_add_distrib] at h
    rw [harm, zero_add, hint, add_zero] at h
    exact h

/-- A rigid motion that obeys Newton's second law with the forces of the potential `U` and central
internal forces satisfies the principle of stationary action for a rigid body. -/
theorem isStationaryRigidOn_of_newton [DecidableEq ι] {U : (ι → Space) → ℝ}
    {D : Set (ι → Space)} {hD : IsOpen D} {hU : ContDiffOn ℝ 2 U D} (hB : B.IsCentered)
    (hs : IsOpen s) (hc : ContDiffOn ℝ 2 c s) (hR : ContDiffOn ℝ 2 R s)
    (hrot : ∀ t ∈ s, IsRotation (R t)) (hmem : ∀ t ∈ s, rigidPath B c R t ∈ D)
    (f : ℝ → ι → ι → Space) (hanti : ∀ t ∈ s, ∀ i j, f t i j = -f t j i)
    (hline : ∀ t ∈ s, ∀ i j, cross (rigidPath B c R t i - rigidPath B c R t j) (f t i j) = 0)
    (hnewton : ∀ t ∈ s, ∀ i, B.mass i • deriv (deriv (rigidPath B c R)) t i
      = particleForce U (rigidPath B c R t) i + ∑ j, f t i j) :
    IsStationaryRigidOn B (particleLagrangian B U D hD hU) s c R :=
  (isStationaryRigidOn_iff hB).2 ⟨hs, hc, hR, hrot, hmem, fun _ ht =>
    equations_of_newton hB hs hc hR (fun t => particleForce U (rigidPath B c R t)) f hanti hline
      hnewton ht⟩

end PhysicsMath.ClassicalMechanics.RigidBodies
