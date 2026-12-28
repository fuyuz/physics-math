module

public import PhysicsMath.ClassicalMechanics.RigidBodies.FreeRotation
public import PhysicsMath.ClassicalMechanics.RigidBodies.Newton

/-!
# The heavy top: the equations of Euler and Poisson from Newton's laws

A rigid body with one fixed point, the origin, moves in a uniform gravitational field `-g e₃`. Its
particles are at `x i (t) = R(t) (p i)`. Each particle obeys Newton's second law
`m i ẍ i = -m i g e₃ + S i + ∑ j, f i j`, with the internal forces `f i j` as in
`RigidBodies/Newton.lean` and the forces `S i` of the support. The support is a **frictionless
pivot** at the fixed point: its forces have no total torque about it, `∑ i, x i × S i = 0`. This
holds in particular if they act only on particles at the fixed point. It is a description of the
system and a hypothesis of the theorems, not a new postulate.

In the body frame, with the direction of the vertical `Γ = R⁻¹ e₃`, the angular velocity `Ω`, the
tensor of inertia `I` about the fixed point, the total mass `M` and the centre of mass `ρ`, this
gives **Euler's** equation and **Poisson's** equation
`I Ω̇ + Ω × I Ω = M g Γ × ρ`, `Γ̇ = Γ × Ω`.
They are written with the vector `d = M g ρ`, so that `M g Γ × ρ = Γ × d`. Conversely, every twice
differentiable rotation that solves them satisfies Newton's law with suitable forces.

## Physical assumptions
- Newton's second law for each particle, with internal forces that are equal, opposite and along
  the line between the particles, uniform gravity and a pivot without friction. These are
  hypotheses of the theorems.

Not covered: friction at the support, a tip that rolls or slides, air resistance.

## Main definitions
- `IsHeavyTop I d s Ω Γ`: the equations of Euler and Poisson during the times `s`
- `centre`, `weight`: the centre of mass `ρ` and `d = M g ρ`

## Main results
- `isHeavyTop_iff_newton`: the equations are equivalent to Newton's laws
- `isHeavyTop_sleeping`: the sleeping top is a solution

## References
- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, Springer, 2nd ed. 1989, §30
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §35, §36
-/

@[expose] public section

open ContinuousLinearMap Set
open scoped InnerProductSpace
open PhysicsMath.Mathematics

namespace PhysicsMath.ClassicalMechanics.RigidBodies

open Mathematics

open Kepler

/-- `Ω` and `Γ` solve the equations of the heavy top during the times `s`:
**Euler's equation** `I Ω̇ + Ω × I Ω = Γ × d` and **Poisson's equation** `Γ̇ = Γ × Ω`, where
`d = M g ρ`. -/
def IsHeavyTop (I : Space →L[ℝ] Space) (d : Space) (s : Set ℝ) (Ω Γ : ℝ → Space) : Prop :=
  ∀ t ∈ s, ∃ W : Space, HasDerivAt Ω W t ∧ I W + cross (Ω t) (I (Ω t)) = cross (Γ t) d
    ∧ HasDerivAt Γ (cross (Γ t) (Ω t)) t

/-- The equations on a smaller set of times. -/
theorem IsHeavyTop.mono {I : Space →L[ℝ] Space} {d : Space} {s u : Set ℝ} {Ω Γ : ℝ → Space}
    (h : IsHeavyTop I d s Ω Γ) (hu : u ⊆ s) : IsHeavyTop I d u Ω Γ :=
  fun t ht => h t (hu ht)

variable {ι : Type*} [Fintype ι]

/-- The centre of mass `ρ` in the body frame. -/
noncomputable def centre (B : Body ι) : Space := B.totalMass⁻¹ • ∑ i, B.mass i • B.pos i

/-- The vector `d = M g ρ` of the weight in the body frame. -/
noncomputable def weight (B : Body ι) (g : ℝ) : Space := g • ∑ i, B.mass i • B.pos i

/-- `d = M g ρ`. -/
theorem weight_eq (B : Body ι) (g : ℝ) : weight B g = (B.totalMass * g) • centre B := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp [weight, centre]
  have hM : B.totalMass ≠ 0 :=
    (Finset.sum_pos (fun i _ => B.mass_pos i) Finset.univ_nonempty).ne'
  rw [weight, centre, smul_smul]
  congr 1
  field_simp

/-- The **direction of the vertical** `Γ = R⁻¹ e₃` in the body frame. -/
noncomputable def vertical (R : ℝ → Space →L[ℝ] Space) (t : ℝ) : Space :=
  adjoint (R t) (unitVec 2)

variable {B : Body ι} {R : ℝ → Space →L[ℝ] Space} {s : Set ℝ} {g : ℝ}

/-- **Poisson's equation** `Γ̇ = Γ × Ω` is a property of every rotation. -/
theorem hasDerivAt_vertical (hs : IsOpen s) (hR : ContDiffOn ℝ 2 R s)
    (hrot : ∀ r ∈ s, IsRotation (R r)) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (vertical R) (cross (vertical R t) (bodyAngularVelocity R t)) t := by
  have hRd := differentiableAt_of_contDiffOn hs hR ht
  have h : HasDerivAt (vertical R) (adjoint (deriv R t) (unitVec 2)) t :=
    ((adjointL.hasFDerivAt.comp_hasDerivAt t hRd.hasDerivAt).clm_apply
      (hasDerivAt_const t (unitVec 2))).congr_deriv (by
        simp only [Function.comp_apply, map_zero, add_zero]
        rfl)
  refine h.congr_deriv (ext_inner_right ℝ fun p => ?_)
  rw [adjoint_inner_left, deriv_rotation_apply_body hs hrot ht hRd, inner_cross_left,
    vertical, adjoint_inner_left]

/-- `Γ` is a unit vector. -/
theorem norm_vertical {t : ℝ} (hR : IsRotation (R t)) : ‖vertical R t‖ = 1 := by
  have h : ‖R t (adjoint (R t) (unitVec 2))‖ = 1 := by
    rw [hR.apply_adjoint_apply]
    simp
  rwa [hR.norm_map] at h

/-- The torque of the particles about the fixed point in terms of the body frame:
`∑ m x × ẍ = R (I Ω̇ + Ω × I Ω)`. -/
theorem sum_cross_acceleration (hs : IsOpen s) (hR : ContDiffOn ℝ 2 R s)
    (hrot : ∀ r ∈ s, IsRotation (R r)) {t : ℝ} (ht : t ∈ s) :
    ∑ i, B.mass i • cross (R t (B.pos i)) (deriv (deriv R) t (B.pos i))
      = R t (B.inertia (deriv (bodyAngularVelocity R) t)
        + cross (bodyAngularVelocity R t) (B.inertia (bodyAngularVelocity R t))) :=
  (hasDerivAt_spin hs hR ht).unique (hasDerivAt_spin_body hs hR hrot ht)

/-- The torque of the weight about the fixed point: `∑ x × (-m g e₃) = R (Γ × d)`. -/
theorem sum_cross_weight {t : ℝ} (hR : IsRotation (R t)) :
    ∑ i, cross (R t (B.pos i)) (-(B.mass i * g) • unitVec 2)
      = R t (cross (vertical R t) (weight B g)) := by
  rw [hR.map_cross, vertical, hR.apply_adjoint_apply]
  have h : ∀ i, cross (R t (B.pos i)) (-(B.mass i * g) • unitVec 2)
      = cross (unitVec 2) (R t (g • B.mass i • B.pos i)) := fun i => by
    rw [cross_anticomm (unitVec 2), map_smul, map_smul, cross_smul_left, cross_smul_left,
      cross_smul_right, smul_smul, neg_smul, mul_comm g]
  simp only [h, weight, Finset.smul_sum, map_sum, cross_sum_right]

/-- **The heavy top from Newton's laws.** For a twice differentiable rotation about the fixed point
the equations of Euler and Poisson hold exactly if there are internal forces `f`, equal, opposite
and along the lines between the particles, and forces `S` of the support without total torque about
the fixed point, with which every particle obeys Newton's second law under gravity. -/
theorem isHeavyTop_iff_newton (hs : IsOpen s) (hR : ContDiffOn ℝ 2 R s)
    (hrot : ∀ r ∈ s, IsRotation (R r)) :
    IsHeavyTop B.inertia (weight B g) s (bodyAngularVelocity R) (vertical R) ↔
      ∃ (S : ℝ → ι → Space) (f : ℝ → ι → ι → Space),
        (∀ t ∈ s, ∀ i j, f t i j = -f t j i)
        ∧ (∀ t ∈ s, ∀ i j, cross (R t (B.pos i) - R t (B.pos j)) (f t i j) = 0)
        ∧ (∀ t ∈ s, ∑ i, cross (R t (B.pos i)) (S t i) = 0)
        ∧ ∀ t ∈ s, ∀ i, B.mass i • deriv (deriv fun r => R r (B.pos i)) t
            = -(B.mass i * g) • unitVec 2 + S t i + ∑ j, f t i j := by
  have hacc : ∀ t ∈ s, ∀ p : Space, deriv (deriv fun r => R r p) t = deriv (deriv R) t p := by
    intro t ht p
    have h : (deriv fun r => R r p) =ᶠ[nhds t] fun r => deriv R r p := by
      filter_upwards [hs.mem_nhds ht] with r hr
      exact (hasDerivAt_arm hs hR hr p).deriv
    exact ((hasDerivAt_arm_velocity hs hR ht p).congr_of_eventuallyEq h).deriv
  have hW : ∀ t ∈ s, HasDerivAt (bodyAngularVelocity R) (deriv (bodyAngularVelocity R) t) t :=
    fun t ht => (differentiableAt_bodyAngularVelocity hs hR ht).hasDerivAt
  constructor
  · intro h
    refine ⟨fun t i => B.mass i • deriv (deriv fun r => R r (B.pos i)) t
      + (B.mass i * g) • unitVec 2, fun _ _ _ => 0, by simp, by simp, fun t ht => ?_,
      fun t ht i => ?_⟩
    · obtain ⟨W, hWd, heq, -⟩ := h t ht
      rw [(hWd.unique (hW t ht) : W = deriv (bodyAngularVelocity R) t)] at heq
      have h1 : ∀ i, cross (R t (B.pos i))
          (B.mass i • deriv (deriv fun r => R r (B.pos i)) t + (B.mass i * g) • unitVec 2)
          = B.mass i • cross (R t (B.pos i)) (deriv (deriv R) t (B.pos i))
            - cross (R t (B.pos i)) (-(B.mass i * g) • unitVec 2) := fun i => by
        rw [hacc t ht, cross_add_right, cross_smul_right,
          cross_smul_right (-(B.mass i * g)), neg_smul, sub_neg_eq_add, cross_smul_right]
      simp only [h1, Finset.sum_sub_distrib]
      rw [sum_cross_acceleration hs hR hrot ht, sum_cross_weight (hrot t ht), heq, sub_self]
    · simp
  · rintro ⟨S, f, hanti, hline, hS, hnewton⟩ t ht
    refine ⟨_, hW t ht, ?_, hasDerivAt_vertical hs hR hrot ht⟩
    have hint : ∑ i, ∑ j, cross (R t (B.pos i)) (f t i j) = 0 := by
      have hg : ∀ i j, cross (R t (B.pos i)) (f t i j) = -cross (R t (B.pos j)) (f t j i) := by
        intro i j
        have h := hline t ht i j
        rw [← crossL_apply, map_sub, sub_apply, sub_eq_zero] at h
        simp only [crossL_apply] at h
        rw [h, hanti t ht i j, ← crossL_apply, map_neg, crossL_apply]
      have h : ∑ i, ∑ j, cross (R t (B.pos i)) (f t i j)
          = -∑ i, ∑ j, cross (R t (B.pos i)) (f t i j) := by
        conv_lhs => rw [Finset.sum_comm]
        simp only [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hg j i
      have h2 : (2 : ℝ) • ∑ i, ∑ j, cross (R t (B.pos i)) (f t i j) = 0 := by
        rw [two_smul]
        nth_rewrite 2 [h]
        exact add_neg_cancel _
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    refine (hrot t ht).injective ?_
    rw [← sum_cross_acceleration hs hR hrot ht, ← sum_cross_weight (hrot t ht)]
    have h := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) =>
      congrArg (cross (R t (B.pos i))) (hnewton t ht i)
    simp only [hacc t ht, cross_smul_right, cross_add_right, cross_sum_right,
      Finset.sum_add_distrib] at h
    rw [hS t ht, hint, add_zero, add_zero] at h
    simpa only [cross_smul_right] using h

/-- **The sleeping top**: the upright rotation `Ω = Ω₃ e₃`, `Γ = e₃` of a top whose centre of mass
is on the third axis of the body, with `e₃` an axis of inertia. -/
theorem isHeavyTop_sleeping {I : Space →L[ℝ] Space} {J : ℝ} (hI : I (unitVec 2) = J • unitVec 2)
    (lam W : ℝ) (s : Set ℝ) :
    IsHeavyTop I (lam • unitVec 2) s (fun _ => W • unitVec 2) fun _ => unitVec 2 := by
  intro t _
  refine ⟨0, hasDerivAt_const _ _, ?_, ?_⟩
  · simp only [map_zero, map_smul, hI, zero_add, cross_smul_left, cross_smul_right, cross_self,
      smul_zero]
  · rw [cross_smul_right, cross_self, smul_zero]
    exact hasDerivAt_const _ _

end PhysicsMath.ClassicalMechanics.RigidBodies
