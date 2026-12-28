module

public import PhysicsMath.ClassicalMechanics.RigidBodies.HeavyTop.Equations

/-!
# Conserved quantities of the heavy top, nutation and precession

Every solution of the equations of Euler and Poisson conserves the energy `Ω·IΩ/2 + d·Γ`
(with `d = M g ρ`), the vertical component `IΩ·Γ` of the angular momentum and `‖Γ‖`. For the
**symmetric top** (Lagrange's top: `I₁ = I₂` and the centre of mass on the third axis,
`d = λ e₃` with `λ = M g ℓ`) also the spin component `Ω₃` is conserved.

The nutation angle `θ` of the symmetric top is given by `u = Γ₃ = cos θ`, which satisfies
`u̇² = (α - β u)(1 - u²) - (b - a u)²` with `a = I₃ Ω₃/I₁`, `b = IΩ·Γ/I₁`, `β = 2λ/I₁` and
`α = (2H - I₃ Ω₃²)/I₁`, where `H` is the energy. Hence `u` stays where this cubic is not negative.
The azimuth `φ` of the axis `n = R e₃` in space satisfies `(n₁² + n₂²) φ̇ = n₁ ṅ₂ - n₂ ṅ₁`, and
`φ̇ = (b - a u)/(1 - u²)`: the **rate of precession**.

## Physical assumptions
- The equations `IsHeavyTop`, derived from Newton's laws in `HeavyTop/Equations.lean`.

No friction at the support, no rolling or sliding tip, no air resistance.

## Main results
- `IsHeavyTop.energy_eq`, `IsHeavyTop.verticalMomentum_eq`, `IsHeavyTop.norm_vertical_eq`
- `IsHeavyTop.spin_eq`: `Ω₃` of the symmetric top
- `IsHeavyTop.nutation`, `IsHeavyTop.cubic_nonneg`
- `azimuth_rate`: the meaning of the precession rate

## References
- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, Springer, 2nd ed. 1989, §30
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §35
-/

@[expose] public section

open ContinuousLinearMap Set
open scoped InnerProductSpace

open PhysicsMath.Mathematics

namespace PhysicsMath.ClassicalMechanics.RigidBodies

open Mathematics

open Kepler

variable {I : Space →L[ℝ] Space} {J : Fin 3 → ℝ} {d : Space} {s : Set ℝ} {Ω Γ : ℝ → Space}
  {t t₁ t₂ : ℝ} {lam : ℝ}

/-- The energy `Ω·IΩ/2 + d·Γ` of the heavy top. -/
noncomputable def topEnergy (I : Space →L[ℝ] Space) (d a c : Space) : ℝ :=
  ⟪a, I a⟫_ℝ / 2 + ⟪d, c⟫_ℝ

/-- The vertical component `IΩ·Γ` of the angular momentum. -/
noncomputable def verticalMomentum (I : Space →L[ℝ] Space) (a c : Space) : ℝ := ⟪I a, c⟫_ℝ

/-- A curve of vectors is differentiated component by component. -/
theorem hasDerivAt_toLp {f g h : ℝ → ℝ} {f' g' h' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun r => (WithLp.toLp 2 ![f r, g r, h r] : Space))
      (WithLp.toLp 2 ![f', g', h']) t := by
  have h1 : HasDerivAt (fun r i => ![f r, g r, h r] i) (fun i => ![f', g', h'] i) t := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact hf
    · exact hg
    · exact hh
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivAt t h1

namespace IsHeavyTop

/-- **Conservation of energy.** -/
theorem energy_eq (h : IsHeavyTop I d s Ω Γ) (hI : (I : Space →ₗ[ℝ] Space).IsSymmetric)
    (hs : IsOpen s) (hs' : IsPreconnected s) (h₁ : t₁ ∈ s) (h₂ : t₂ ∈ s) :
    topEnergy I d (Ω t₁) (Γ t₁) = topEnergy I d (Ω t₂) (Γ t₂) := by
  refine eq_of_hasDerivAt_zero (f := fun t => topEnergy I d (Ω t) (Γ t)) hs hs'
    (fun t ht => ?_) h₁ h₂
  obtain ⟨W, hW, heq, hΓ⟩ := h t ht
  have hd := ((hW.inner ℝ (I.hasFDerivAt.comp_hasDerivAt t hW)).div_const 2).add
    ((hasDerivAt_const t d).inner ℝ hΓ)
  refine hd.congr_deriv ?_
  have hsym : ⟪W, I (Ω t)⟫_ℝ = ⟪Ω t, I W⟫_ℝ := by
    rw [real_inner_comm]
    exact hI _ _
  have h00 : ⟪Ω t, cross (Ω t) (I (Ω t))⟫_ℝ = 0 := by
    simp only [inner_eq, cross_apply_zero, cross_apply_one, cross_apply_two]
    ring
  have h0 : ⟪Ω t, I W⟫_ℝ = ⟪Ω t, cross (Γ t) d⟫_ℝ := by
    rw [eq_sub_of_add_eq heq, inner_sub_right, h00, sub_zero]
  have h1 : ⟪Ω t, cross (Γ t) d⟫_ℝ = -⟪d, cross (Γ t) (Ω t)⟫_ℝ := by
    simp only [inner_eq, cross_apply_zero, cross_apply_one, cross_apply_two]
    ring
  change (⟪Ω t, I W⟫_ℝ + ⟪W, I (Ω t)⟫_ℝ) / 2 + (⟪d, cross (Γ t) (Ω t)⟫_ℝ + ⟪0, Γ t⟫_ℝ) = 0
  rw [hsym, h0, h1, inner_zero_left]
  ring

/-- **Conservation of the vertical component of the angular momentum.** -/
theorem verticalMomentum_eq (h : IsHeavyTop I d s Ω Γ) (hs : IsOpen s) (hs' : IsPreconnected s)
    (h₁ : t₁ ∈ s) (h₂ : t₂ ∈ s) :
    verticalMomentum I (Ω t₁) (Γ t₁) = verticalMomentum I (Ω t₂) (Γ t₂) := by
  refine eq_of_hasDerivAt_zero (f := fun t => verticalMomentum I (Ω t) (Γ t)) hs hs'
    (fun t ht => ?_) h₁ h₂
  obtain ⟨W, hW, heq, hΓ⟩ := h t ht
  have hd := (I.hasFDerivAt.comp_hasDerivAt t hW).inner ℝ hΓ
  refine hd.congr_deriv ?_
  change ⟪I (Ω t), cross (Γ t) (Ω t)⟫_ℝ + ⟪I W, Γ t⟫_ℝ = 0
  rw [eq_sub_of_add_eq heq]
  simp only [inner_eq, PiLp.sub_apply, cross_apply_zero, cross_apply_one, cross_apply_two]
  ring

/-- **`‖Γ‖` is constant**; for a rotation it is `1`. -/
theorem norm_vertical_eq (h : IsHeavyTop I d s Ω Γ) (hs : IsOpen s) (hs' : IsPreconnected s)
    (h₁ : t₁ ∈ s) (h₂ : t₂ ∈ s) : ‖Γ t₁‖ ^ 2 = ‖Γ t₂‖ ^ 2 := by
  refine eq_of_hasDerivAt_zero (f := fun t => ‖Γ t‖ ^ 2) hs hs' (fun t ht => ?_) h₁ h₂
  obtain ⟨W, -, -, hΓ⟩ := h t ht
  refine hΓ.norm_sq.congr_deriv ?_
  rw [inner_cross_cycle, inner_cross_cycle, cross_self, inner_zero_right, mul_zero]

/-- The components of Euler's and Poisson's equations for the symmetric top. -/
theorem symmetric_components (h : IsHeavyTop I (lam • unitVec 2) s Ω Γ)
    (hI : HasPrincipalMoments I J) (hsym : J 1 = J 0) (ht : t ∈ s) :
    ∃ W : Space, HasDerivAt Ω W t
      ∧ J 0 * W 0 = (J 0 - J 2) * Ω t 1 * Ω t 2 + lam * Γ t 1
      ∧ J 0 * W 1 = (J 2 - J 0) * Ω t 2 * Ω t 0 - lam * Γ t 0
      ∧ J 2 * W 2 = 0
      ∧ HasDerivAt Γ (cross (Γ t) (Ω t)) t := by
  obtain ⟨W, hW, heq, hΓ⟩ := h t ht
  have e : ∀ k : Fin 3, J k * W k + cross (Ω t) (I (Ω t)) k = cross (Γ t) (lam • unitVec 2) k := by
    intro k
    have h := congrArg (fun y : Space => y k) heq
    simpa only [PiLp.add_apply, hI.apply] using h
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  simp only [cross_apply_zero, cross_apply_one, cross_apply_two, hI.apply, cross_smul_right,
    PiLp.smul_apply, smul_eq_mul, hsym] at e0 e1 e2
  simp at e0 e1 e2
  refine ⟨W, hW, ?_, ?_, ?_, hΓ⟩
  · linear_combination e0
  · linear_combination e1
  · linear_combination e2

/-- **The spin `Ω₃` of the symmetric top is constant.** -/
theorem spin_eq (h : IsHeavyTop I (lam • unitVec 2) s Ω Γ) (hI : HasPrincipalMoments I J)
    (hsym : J 1 = J 0) (hJ2 : 0 < J 2) (hs : IsOpen s) (hs' : IsPreconnected s) (h₁ : t₁ ∈ s)
    (h₂ : t₂ ∈ s) : Ω t₁ 2 = Ω t₂ 2 := by
  refine eq_of_hasDerivAt_zero (f := fun t => Ω t 2) hs hs' (fun t ht => ?_) h₁ h₂
  obtain ⟨W, hW, -, -, e2, -⟩ := h.symmetric_components hI hsym ht
  have h0 : W 2 = 0 := (mul_eq_zero.1 e2).resolve_left hJ2.ne'
  exact h0 ▸ hasDerivAt_component hW 2

/-- The rate of change of `u = Γ₃ = cos θ`. -/
theorem hasDerivAt_cos_nutation (h : IsHeavyTop I d s Ω Γ) (ht : t ∈ s) :
    HasDerivAt (fun r => Γ r 2) (Γ t 0 * Ω t 1 - Γ t 1 * Ω t 0) t := by
  obtain ⟨W, -, -, hΓ⟩ := h t ht
  exact (hasDerivAt_component hΓ 2).congr_deriv (cross_apply_two _ _)

/-- **Nutation**: for a symmetric top with `‖Γ‖ = 1`, `u = cos θ` satisfies
`u̇² = (α - β u)(1 - u²) - (b - a u)²`, where `a = I₃ Ω₃/I₁`, `b = IΩ·Γ/I₁`, `β = 2λ/I₁` and
`α = (2H - I₃ Ω₃²)/I₁`. -/
theorem nutation (h : IsHeavyTop I (lam • unitVec 2) s Ω Γ) (hI : HasPrincipalMoments I J)
    (hsym : J 1 = J 0) (hJ0 : 0 < J 0) (ht : t ∈ s) (hΓ : ‖Γ t‖ = 1) :
    (deriv (fun r => Γ r 2) t) ^ 2
      = ((2 * topEnergy I (lam • unitVec 2) (Ω t) (Γ t) - J 2 * Ω t 2 ^ 2) / J 0
          - 2 * lam / J 0 * Γ t 2) * (1 - Γ t 2 ^ 2)
        - (verticalMomentum I (Ω t) (Γ t) / J 0 - J 2 * Ω t 2 / J 0 * Γ t 2) ^ 2 := by
  rw [(h.hasDerivAt_cos_nutation ht).deriv]
  have hn : Γ t 0 ^ 2 + Γ t 1 ^ 2 + Γ t 2 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq (Γ t)
    rw [hΓ, one_pow, Fin.sum_univ_three] at h
    exact h.symm
  have hE : (2 * topEnergy I (lam • unitVec 2) (Ω t) (Γ t) - J 2 * Ω t 2 ^ 2) / J 0
      - 2 * lam / J 0 * Γ t 2 = Ω t 0 ^ 2 + Ω t 1 ^ 2 := by
    have h1 : topEnergy I (lam • unitVec 2) (Ω t) (Γ t)
        = (J 0 * (Ω t 0 ^ 2 + Ω t 1 ^ 2) + J 2 * Ω t 2 ^ 2) / 2 + lam * Γ t 2 := by
      rw [topEnergy, real_inner_smul_left, EuclideanSpace.inner_single_left, inner_eq, hI.apply,
        hI.apply, hI.apply, hsym]
      simp
      ring
    rw [h1]
    field_simp
    ring
  have hL : verticalMomentum I (Ω t) (Γ t) / J 0 - J 2 * Ω t 2 / J 0 * Γ t 2
      = Γ t 0 * Ω t 0 + Γ t 1 * Ω t 1 := by
    rw [verticalMomentum, inner_eq, hI.apply, hI.apply, hI.apply, hsym]
    field_simp
    ring
  rw [hE, hL]
  have h2 : 1 - Γ t 2 ^ 2 = Γ t 0 ^ 2 + Γ t 1 ^ 2 := by linear_combination -hn
  rw [h2]
  ring

/-- Hence `u = cos θ` stays where the cubic is not negative. -/
theorem cubic_nonneg (h : IsHeavyTop I (lam • unitVec 2) s Ω Γ) (hI : HasPrincipalMoments I J)
    (hsym : J 1 = J 0) (hJ0 : 0 < J 0) (ht : t ∈ s) (hΓ : ‖Γ t‖ = 1) :
    0 ≤ ((2 * topEnergy I (lam • unitVec 2) (Ω t) (Γ t) - J 2 * Ω t 2 ^ 2) / J 0
          - 2 * lam / J 0 * Γ t 2) * (1 - Γ t 2 ^ 2)
        - (verticalMomentum I (Ω t) (Γ t) / J 0 - J 2 * Ω t 2 / J 0 * Γ t 2) ^ 2 :=
  h.nutation hI hsym hJ0 ht hΓ ▸ sq_nonneg _

/-- The horizontal part of the vertical momentum: `Γ₁Ω₁ + Γ₂Ω₂ = b - a u`. -/
theorem horizontal_eq (hI : HasPrincipalMoments I J) (hsym : J 1 = J 0) (hJ0 : 0 < J 0)
    (a c : Space) :
    c 0 * a 0 + c 1 * a 1 = verticalMomentum I a c / J 0 - J 2 * a 2 / J 0 * c 2 := by
  rw [verticalMomentum, inner_eq, hI.apply, hI.apply, hI.apply, hsym]
  field_simp
  ring

end IsHeavyTop

/-! ### The azimuth of the axis -/

/-- **The rate of precession.** Let `n = R e₃` be the axis of the body in space, `u = n₃ = Γ₃` and
`Ω` the angular velocity in the body frame. Then the horizontal part of `n` has the squared length
`1 - u²`, and `n₁ ṅ₂ - n₂ ṅ₁ = Γ₁Ω₁ + Γ₂Ω₂`. Since `n₁ ṅ₂ - n₂ ṅ₁ = (n₁² + n₂²) φ̇` for the azimuth
`φ` of `n`, this is `(1 - u²) φ̇ = Γ₁Ω₁ + Γ₂Ω₂`, which equals `b - a u` for the symmetric top. -/
theorem azimuth_rate {R : ℝ → Space →L[ℝ] Space} (hs : IsOpen s) (hR : ContDiffOn ℝ 2 R s)
    (hrot : ∀ r ∈ s, IsRotation (R r)) (ht : t ∈ s) :
    R t (unitVec 2) 2 = vertical R t 2
      ∧ (R t (unitVec 2) 0) ^ 2 + (R t (unitVec 2) 1) ^ 2 = 1 - (vertical R t 2) ^ 2
      ∧ R t (unitVec 2) 0 * deriv (fun r => R r (unitVec 2)) t 1
          - R t (unitVec 2) 1 * deriv (fun r => R r (unitVec 2)) t 0
        = vertical R t 0 * bodyAngularVelocity R t 0
          + vertical R t 1 * bodyAngularVelocity R t 1 := by
  have h2 : R t (unitVec 2) 2 = vertical R t 2 := by
    have h := adjoint_inner_left (R t) (unitVec 2) (unitVec 2)
    rw [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left] at h
    simpa [vertical] using h.symm
  have hn : ‖R t (unitVec 2)‖ = 1 := by
    rw [(hrot t ht).norm_map]
    simp
  have hsq := EuclideanSpace.real_norm_sq_eq (R t (unitVec 2))
  rw [hn, one_pow, Fin.sum_univ_three, h2] at hsq
  refine ⟨h2, by linear_combination -hsq, ?_⟩
  have hd : deriv (fun r => R r (unitVec 2)) t =
      R t (cross (bodyAngularVelocity R t) (unitVec 2)) := by
    rw [(hasDerivAt_arm hs hR ht (unitVec 2)).deriv,
      deriv_rotation_apply_body hs hrot ht (differentiableAt_of_contDiffOn hs hR ht)]
  set Ω := bodyAngularVelocity R t with hΩ
  have h3 : cross (R t (unitVec 2)) (R t (cross Ω (unitVec 2)))
      = R t (Ω - Ω 2 • unitVec 2) := by
    rw [← (hrot t ht).map_cross, cross_cross]
    congr 1
    rw [real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]
    simp
  have h4 := congrArg (fun y : Space => y 2) h3
  simp only [cross_apply_two] at h4
  have h5 : R t (Ω - Ω 2 • unitVec 2) 2 = ⟪vertical R t, Ω - Ω 2 • unitVec 2⟫_ℝ := by
    rw [vertical, adjoint_inner_left, EuclideanSpace.inner_single_left]
    simp
  rw [hd, h4, h5, inner_sub_right, real_inner_smul_right, EuclideanSpace.inner_single_right,
    inner_eq]
  simp
  ring

end PhysicsMath.ClassicalMechanics.RigidBodies
