module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import PhysicsMath.ClassicalMechanics.RigidBodies.EquationsOfMotion

/-!
# Free rotation of a rigid body

Without forces Euler's equations are `I Ω̇ + Ω × I Ω = 0`. The rotational energy `⟪Ω, I Ω⟫/2` and
the squared angular momentum `‖I Ω‖²` are conserved. In the basis of the principal axes, with the
principal moments of inertia `J 0`, `J 1`, `J 2`, the equations are
`J 0 Ω̇ 0 = (J 1 - J 2) Ω 1 Ω 2` and cyclically. For a symmetric top, `J 0 = J 1`, the component
`Ω 2` is constant and `(Ω 0, Ω 1)` turns in the body frame with the frequency
`(J 2 - J 0) Ω 2 / J 0`.

## Physical assumptions
- The principle of stationary action for a rigid body, `IsStationaryRigidOn` (from
  `RigidBodies/Postulates.lean`), which gives Euler's equations.

## Main results
- `isFreeRotation_of_isStationaryRigidOn`: without potential energy, `Ω` is a free rotation
- `IsFreeRotation.energy_eq`, `IsFreeRotation.norm_sq_angularMomentum_eq`: the conservation laws
- `IsFreeRotation.symmetricTop`: precession of the symmetric top

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §36, §37
-/

@[expose] public section

open ContinuousLinearMap Real Set
open scoped InnerProductSpace

open PhysicsMath.Mathematics

namespace PhysicsMath.ClassicalMechanics.RigidBodies

open Kepler Lagrangian

/-- `Ω` solves Euler's equations without torque, `I Ω̇ + Ω × I Ω = 0`, during the times `s`. -/
def IsFreeRotation (I : Space →L[ℝ] Space) (s : Set ℝ) (Ω : ℝ → Space) : Prop :=
  ∀ t ∈ s, ∃ W : Space, HasDerivAt Ω W t ∧ I W + cross (Ω t) (I (Ω t)) = 0

/-- `I` is diagonal in the standard basis with the **principal moments of inertia** `J k`: the body
coordinates are the principal axes. -/
def HasPrincipalMoments (I : Space →L[ℝ] Space) (J : Fin 3 → ℝ) : Prop :=
  ∀ k, I (unit k) = J k • unit k

/-- **Without forces** the angular velocity in the body frame of a rigid body whose action is
stationary solves Euler's equations without torque. -/
theorem isFreeRotation_of_isStationaryRigidOn {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Body ι}
    {c : ℝ → Space} {R : ℝ → Space →L[ℝ] Space} {s : Set ℝ} (hB : B.IsCentered)
    (h : IsStationaryRigidOn B (particleLagrangian B (fun _ => 0) univ isOpen_univ
      contDiffOn_const) s c R) :
    IsFreeRotation B.inertia s (bodyAngularVelocity R) := by
  obtain ⟨hs, -, hR, -, -, heq⟩ := (isStationaryRigidOn_iff_euler hB).1 h
  intro t ht
  refine ⟨_, (differentiableAt_bodyAngularVelocity hs hR ht).hasDerivAt, ?_⟩
  have hF : ∀ (x : ι → Space) (i : ι), particleForce (fun _ => 0) x i = 0 := fun x i => by
    simp [particleForce]
  have hN : torque B R (particleForce (fun _ => 0) (rigidPath B c R t)) t = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hF, cross_zero_right]
  rw [(heq t ht).2, hN, map_zero]

namespace IsFreeRotation

variable {I : Space →L[ℝ] Space} {s : Set ℝ} {Ω : ℝ → Space} {t₁ t₂ : ℝ}

/-- **Conservation of the rotational energy** `⟪Ω, I Ω⟫/2`. -/
theorem energy_eq (h : IsFreeRotation I s Ω) (hI : (I : Space →ₗ[ℝ] Space).IsSymmetric)
    (hs : IsOpen s) (hs' : IsPreconnected s) (h₁ : t₁ ∈ s) (h₂ : t₂ ∈ s) :
    ⟪Ω t₁, I (Ω t₁)⟫_ℝ / 2 = ⟪Ω t₂, I (Ω t₂)⟫_ℝ / 2 := by
  refine eq_of_hasDerivAt_zero (f := fun t => ⟪Ω t, I (Ω t)⟫_ℝ / 2) hs hs' (fun t ht => ?_) h₁ h₂
  obtain ⟨W, hW, heq⟩ := h t ht
  have hd := (hW.inner ℝ (I.hasFDerivAt.comp_hasDerivAt t hW)).div_const 2
  refine hd.congr_deriv ?_
  have hsym : ⟪W, I (Ω t)⟫_ℝ = ⟪Ω t, I W⟫_ℝ := by
    rw [real_inner_comm]
    exact hI _ _
  have h0 : ⟪Ω t, I W⟫_ℝ = 0 := by
    rw [eq_neg_of_add_eq_zero_left heq, inner_neg_right, inner_cross_cycle, inner_cross_cycle,
      cross_self, inner_zero_right, neg_zero]
  change (⟪Ω t, I W⟫_ℝ + ⟪W, I (Ω t)⟫_ℝ) / 2 = 0
  rw [hsym, h0, add_zero, zero_div]

/-- **Conservation of the squared angular momentum** `‖I Ω‖²`. -/
theorem norm_sq_angularMomentum_eq (h : IsFreeRotation I s Ω) (hs : IsOpen s)
    (hs' : IsPreconnected s) (h₁ : t₁ ∈ s) (h₂ : t₂ ∈ s) :
    ‖I (Ω t₁)‖ ^ 2 = ‖I (Ω t₂)‖ ^ 2 := by
  refine eq_of_hasDerivAt_zero (f := fun t => ‖I (Ω t)‖ ^ 2) hs hs' (fun t ht => ?_) h₁ h₂
  obtain ⟨W, hW, heq⟩ := h t ht
  refine (I.hasFDerivAt.comp_hasDerivAt t hW).norm_sq.congr_deriv ?_
  rw [Function.comp_apply, eq_neg_of_add_eq_zero_left heq, inner_neg_right, inner_cross_cycle,
    cross_self, inner_zero_right, neg_zero, mul_zero]

end IsFreeRotation

/-! ### Principal axes -/

variable {I : Space →L[ℝ] Space} {J : Fin 3 → ℝ} {s : Set ℝ} {Ω : ℝ → Space}

/-- In principal axes `I` multiplies each component by the principal moment. -/
theorem HasPrincipalMoments.apply (h : HasPrincipalMoments I J) (a : Space) (k : Fin 3) :
    I a k = J k * a k := by
  have ha : a = a 0 • unit 0 + a 1 • unit 1 + a 2 • unit 2 := by
    ext i
    fin_cases i <;> simp
  have hI : I a = a 0 • J 0 • unit 0 + a 1 • J 1 • unit 1 + a 2 • J 2 • unit 2 := by
    conv_lhs => rw [ha]
    simp only [map_add, map_smul, h _]
  rw [hI]
  fin_cases k <;> simp [mul_comm]

/-- An operator with principal moments is symmetric. -/
theorem HasPrincipalMoments.isSymmetric (h : HasPrincipalMoments I J) :
    (I : Space →ₗ[ℝ] Space).IsSymmetric := fun a b => by
  change ⟪I a, b⟫_ℝ = ⟪a, I b⟫_ℝ
  simp only [inner_eq, h.apply]
  ring

/-- **Euler's equations in principal axes**: `J k Ω̇ k = (J (k+1) - J (k+2)) Ω (k+1) Ω (k+2)`. -/
theorem isFreeRotation_iff_components (h : HasPrincipalMoments I J) :
    IsFreeRotation I s Ω ↔ ∀ t ∈ s, ∃ W : Space, HasDerivAt Ω W t
      ∧ ∀ k : Fin 3, J k * W k = (J (k + 1) - J (k + 2)) * Ω t (k + 1) * Ω t (k + 2) := by
  have key : ∀ (W a : Space), I W + cross a (I a) = 0
      ↔ ∀ k : Fin 3, J k * W k = (J (k + 1) - J (k + 2)) * a (k + 1) * a (k + 2) := by
    intro W a
    have h3 : ∀ k : Fin 3, (I W + cross a (I a)) k
        = J k * W k - (J (k + 1) - J (k + 2)) * a (k + 1) * a (k + 2) := by
      intro k
      fin_cases k
      · change I W 0 + cross a (I a) 0 = J 0 * W 0 - (J 1 - J 2) * a 1 * a 2
        rw [cross_apply_zero, h.apply, h.apply, h.apply]
        ring
      · change I W 1 + cross a (I a) 1 = J 1 * W 1 - (J 2 - J 0) * a 2 * a 0
        rw [cross_apply_one, h.apply, h.apply, h.apply]
        ring
      · change I W 2 + cross a (I a) 2 = J 2 * W 2 - (J 0 - J 1) * a 0 * a 1
        rw [cross_apply_two, h.apply, h.apply, h.apply]
        ring
    constructor
    · intro h0 k
      rw [← sub_eq_zero, ← h3, h0]
      rfl
    · intro h0
      ext k
      rw [h3, h0, sub_self]
      rfl
  exact forall₂_congr fun t _ => exists_congr fun W => and_congr_right fun _ => key W (Ω t)

/-- The derivative of a component of a path. -/
theorem hasDerivAt_component {W : Space} {t : ℝ} (hW : HasDerivAt Ω W t) (k : Fin 3) :
    HasDerivAt (fun r => Ω r k) (W k) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t hW

/-- **The symmetric top**: for `J 0 = J 1` the component `Ω 2` is constant and `(Ω 0, Ω 1)` turns
with the frequency `(J 2 - J 0) Ω 2 / J 0` in the body frame. -/
theorem IsFreeRotation.symmetricTop (h : IsFreeRotation I s Ω) (hI : HasPrincipalMoments I J)
    (hJ0 : 0 < J 0) (hJ2 : 0 < J 2) (hsym : J 1 = J 0) (hs : IsOpen s) (hs' : IsPreconnected s)
    {t₀ t : ℝ} (h₀ : t₀ ∈ s) (ht : t ∈ s) :
    Ω t 2 = Ω t₀ 2
      ∧ Ω t 0 = Ω t₀ 0 * cos ((J 2 - J 0) * Ω t₀ 2 / J 0 * (t - t₀))
        - Ω t₀ 1 * sin ((J 2 - J 0) * Ω t₀ 2 / J 0 * (t - t₀))
      ∧ Ω t 1 = Ω t₀ 0 * sin ((J 2 - J 0) * Ω t₀ 2 / J 0 * (t - t₀))
        + Ω t₀ 1 * cos ((J 2 - J 0) * Ω t₀ 2 / J 0 * (t - t₀)) := by
  have hc := (isFreeRotation_iff_components hI).1 h
  have h2 : ∀ r ∈ s, Ω r 2 = Ω t₀ 2 := by
    intro r hr
    refine eq_of_hasDerivAt_zero (f := fun r => Ω r 2) hs hs' (fun u hu => ?_) hr h₀
    obtain ⟨W, hW, heq⟩ := hc u hu
    have h := heq 2
    change J 2 * W 2 = (J 0 - J 1) * Ω u 0 * Ω u 1 at h
    rw [hsym, sub_self, zero_mul, zero_mul] at h
    have h0 : W 2 = 0 := (mul_eq_zero.1 h).resolve_left hJ2.ne'
    exact h0 ▸ hasDerivAt_component hW 2
  set f := (J 2 - J 0) * Ω t₀ 2 / J 0 with hf
  have hd : ∀ u ∈ s, HasDerivAt (fun r => Ω r 0) (-f * Ω u 1) u
      ∧ HasDerivAt (fun r => Ω r 1) (f * Ω u 0) u := by
    intro u hu
    obtain ⟨W, hW, heq⟩ := hc u hu
    have e0 := heq 0
    have e1 := heq 1
    change J 0 * W 0 = (J 1 - J 2) * Ω u 1 * Ω u 2 at e0
    change J 1 * W 1 = (J 2 - J 0) * Ω u 2 * Ω u 0 at e1
    rw [h2 u hu, hsym] at e0 e1
    have hJ := hJ0.ne'
    constructor
    · refine (hasDerivAt_component hW 0).congr_deriv (mul_left_cancel₀ hJ ?_)
      rw [e0, hf]
      field_simp
      ring
    · refine (hasDerivAt_component hW 1).congr_deriv (mul_left_cancel₀ hJ ?_)
      rw [e1, hf]
      field_simp
  -- the components in the turning frame are constant
  have hθ : ∀ u, HasDerivAt (fun r => f * (r - t₀)) f u := fun u => by
    simpa using ((hasDerivAt_id u).sub_const t₀).const_mul f
  have hA : Ω t 0 * cos (f * (t - t₀)) + Ω t 1 * sin (f * (t - t₀)) = Ω t₀ 0 := by
    have := eq_of_hasDerivAt_zero
      (f := fun r => Ω r 0 * cos (f * (r - t₀)) + Ω r 1 * sin (f * (r - t₀))) hs hs'
      (fun u hu => (((hd u hu).1.mul (hθ u).cos).add ((hd u hu).2.mul (hθ u).sin)).congr_deriv
        (by ring)) ht h₀
    simpa using this
  have hB : Ω t 1 * cos (f * (t - t₀)) - Ω t 0 * sin (f * (t - t₀)) = Ω t₀ 1 := by
    have := eq_of_hasDerivAt_zero
      (f := fun r => Ω r 1 * cos (f * (r - t₀)) - Ω r 0 * sin (f * (r - t₀))) hs hs'
      (fun u hu => (((hd u hu).2.mul (hθ u).cos).sub ((hd u hu).1.mul (hθ u).sin)).congr_deriv
        (by ring)) ht h₀
    simpa using this
  refine ⟨h2 t ht, ?_, ?_⟩
  · rw [← hA, ← hB]
    linear_combination (-(Ω t 0)) * sin_sq_add_cos_sq (f * (t - t₀))
  · rw [← hA, ← hB]
    linear_combination (-(Ω t 1)) * sin_sq_add_cos_sq (f * (t - t₀))

end PhysicsMath.ClassicalMechanics.RigidBodies
