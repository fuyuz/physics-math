module

public import PhysicsMath.Elasticity.Statics.Kolosov

/-!
# Stress concentration at a round hole

A plate with a round hole of radius `a` under the tension `S` along `x` (Kirsch): the stress along
the edge of the hole is `S (1 - 2 cos 2θ)`, between `-S` and `3 S`. The factor `3` does not depend
on the size of the hole or on the material. In antiplane shear `τ` the factor is `2`.

## Physical assumptions
- Linear isotropic elasticity (`Linear/Postulates.lean`), a long body in plane strain. The stresses
  do not depend on `lam`, so a thin plate in plane stress has the same ones (see `Kolosov.lean`).

## Main definitions
- `kirschPhi S a`, `kirschPsi S a`, `holeShear τ a`

## Main results
- `isEquilibriumAt_kirsch`, `kirsch_traction_free`, `tendsto_kirsch_stress`
- `kirsch_hoop_stress`: `S (1 - 2 cos 2θ)`
- `isEquilibriumAt_holeShear`, `holeShear_traction_free`, `tendsto_holeShear_stress`,
  `holeShear_stress_pole`: the stress `2 τ`

## Not covered
Uniqueness of the solution, elliptic holes, and holes in plates of finite width.

## References
- G. Kirsch, *Die Theorie der Elastizität und die Bedürfnisse der Festigkeitslehre*, Z. Ver. Dtsch.
  Ing. **42**, 797 (1898)
-/

@[expose] public section

open Complex Filter Bornology PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
  PhysicsMath.Elasticity.Linear
open scoped Topology ComplexConjugate

namespace PhysicsMath.Elasticity.Statics

variable {S a τ lam mu θ : ℝ} {x : Event} {z : ℂ}

/-- The first potential of Kirsch's solution, `(S/4)(z + 2a²/z)`. -/
noncomputable def kirschPhi (S a : ℝ) (z : ℂ) : ℂ := S / 4 * (z + 2 * a ^ 2 * z⁻¹)

/-- The second potential of Kirsch's solution, `-(S/2)(z + a²/z - a⁴/z³)`. -/
noncomputable def kirschPsi (S a : ℝ) (z : ℂ) : ℂ :=
  -(S / 2) * (z + a ^ 2 * z⁻¹ - a ^ 4 * (z ^ 3)⁻¹)

private theorem hasDerivAt_kirschPhi (hz : z ≠ 0) :
    HasDerivAt (kirschPhi S a) (S / 4 * (1 - 2 * a ^ 2 * (z ^ 2)⁻¹)) z := by
  refine (((hasDerivAt_id z).add ((hasDerivAt_inv hz).const_mul (2 * (a : ℂ) ^ 2))).const_mul
    ((S : ℂ) / 4)).congr_deriv ?_
  ring

private theorem hasDerivAt_deriv_kirschPhi (hz : z ≠ 0) :
    HasDerivAt (deriv (kirschPhi S a)) (S * a ^ 2 * (z ^ 3)⁻¹) z := by
  have h : deriv (kirschPhi S a) =ᶠ[𝓝 z] fun w => S / 4 * (1 - 2 * a ^ 2 * (w ^ 2)⁻¹) :=
    (isOpen_ne.eventually_mem hz).mono fun w hw => (hasDerivAt_kirschPhi hw).deriv
  have h2 := ((((hasDerivAt_pow 2 z).inv (pow_ne_zero 2 hz)).const_mul
    (2 * (a : ℂ) ^ 2)).const_sub 1).const_mul ((S : ℂ) / 4)
  refine (h2.congr_of_eventuallyEq h).congr_deriv ?_
  push_cast
  field_simp
  ring

private theorem hasDerivAt_kirschPsi (hz : z ≠ 0) :
    HasDerivAt (kirschPsi S a)
      (-(S / 2) * (1 - a ^ 2 * (z ^ 2)⁻¹ + 3 * a ^ 4 * (z ^ 4)⁻¹)) z := by
  have h := (((hasDerivAt_id z).add ((hasDerivAt_inv hz).const_mul ((a : ℂ) ^ 2))).sub
    (((hasDerivAt_pow 3 z).inv (pow_ne_zero 3 hz)).const_mul ((a : ℂ) ^ 4))).const_mul
    (-((S : ℂ) / 2))
  refine h.congr_deriv ?_
  push_cast
  field_simp
  ring

private theorem differentiableOn_kirsch :
    DifferentiableOn ℂ (kirschPhi S a) {0}ᶜ ∧ DifferentiableOn ℂ (kirschPsi S a) {0}ᶜ :=
  ⟨fun _ hw => (hasDerivAt_kirschPhi hw).differentiableAt.differentiableWithinAt,
    fun _ hw => (hasDerivAt_kirschPsi hw).differentiableAt.differentiableWithinAt⟩

private theorem kolosovPsi_kirsch (hz : z ≠ 0) :
    kolosovPsi (kirschPhi S a) (kirschPsi S a) z
      = conj z * (S * a ^ 2 * (z ^ 3)⁻¹)
        + -(S / 2) * (1 - a ^ 2 * (z ^ 2)⁻¹ + 3 * a ^ 4 * (z ^ 4)⁻¹) := by
  rw [kolosovPsi, (hasDerivAt_deriv_kirschPhi hz).deriv, (hasDerivAt_kirschPsi hz).deriv]

/-- **Kirsch's solution is in equilibrium** everywhere off the axis of the hole. -/
theorem isEquilibriumAt_kirsch (h : lam + mu ≠ 0) (hx : complexCoord x ≠ 0) (S a : ℝ) :
    IsEquilibriumAt lam mu (kolosovDisp lam mu (kirschPhi S a) (kirschPsi S a)) x :=
  isEquilibriumAt_kolosovDisp h differentiableOn_kirsch.1 differentiableOn_kirsch.2
    isOpen_compl_singleton hx

/-- A point of the circle of radius `a` as `a e^{iθ}`. -/
private theorem normal_facts (θ : ℝ) :
    ‖exp (θ * I)‖ = 1 ∧ conj (exp (θ * I)) = (exp (θ * I))⁻¹ ∧
      exp (θ * I) ^ 2 + (exp (θ * I) ^ 2)⁻¹ = 2 * Real.cos (2 * θ) := by
  have h1 : ‖exp (θ * I)‖ = 1 := norm_exp_ofReal_mul_I θ
  refine ⟨h1, (inv_eq_conj h1).symm, ?_⟩
  rw [ofReal_cos, ofReal_mul, ofReal_ofNat, two_cos, ← exp_natCast_mul, ← exp_neg]
  push_cast
  ring_nf

/-- The two potentials on the edge of the hole. -/
private theorem kirsch_boundary (ha : a ≠ 0) (hx : complexCoord x = a * exp (θ * I)) (S : ℝ) :
    complexCoord x ≠ 0 ∧
      2 * (deriv (kirschPhi S a) (complexCoord x)).re = S / 2 - S * Real.cos (2 * θ) ∧
      kolosovPsi (kirschPhi S a) (kirschPsi S a) (complexCoord x) * exp (θ * I) ^ 2
        = (S / 2 - S * Real.cos (2 * θ) : ℝ) := by
  obtain ⟨-, h2, h3⟩ := normal_facts θ
  set n := exp (θ * I) with hn
  have hn0 : n ≠ 0 := exp_ne_zero _
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha
  have hz : complexCoord x ≠ 0 := hx ▸ mul_ne_zero ha' hn0
  have hzc : conj (complexCoord x) = a * n⁻¹ := by rw [hx, map_mul, conj_ofReal, h2]
  refine ⟨hz, ?_, ?_⟩
  · apply ofReal_injective
    have h4 : (a : ℂ) ^ 2 * ((complexCoord x) ^ 2)⁻¹ = (n ^ 2)⁻¹ := by
      rw [hx]
      field_simp
    have h5 : deriv (kirschPhi S a) (complexCoord x) = S / 4 * (1 - 2 * (n ^ 2)⁻¹) := by
      rw [(hasDerivAt_kirschPhi hz).deriv, ← h4, mul_assoc]
    rw [show ((2 * (deriv (kirschPhi S a) (complexCoord x)).re : ℝ) : ℂ)
        = deriv (kirschPhi S a) (complexCoord x) + conj (deriv (kirschPhi S a) (complexCoord x)) by
      rw [add_conj], h5]
    simp only [map_mul, map_sub, map_one, map_inv₀, map_pow, map_div₀, conj_ofReal, map_ofNat, h2,
      inv_pow, inv_inv]
    rw [ofReal_sub, ofReal_div, ofReal_mul, ofReal_ofNat]
    linear_combination -((S : ℂ) / 2) * h3
  · rw [kolosovPsi_kirsch hz, hzc, hx, ofReal_sub, ofReal_div, ofReal_mul, ofReal_ofNat]
    have h4 : (S : ℂ) / 2 - S * Real.cos (2 * θ) = S / 2 - S / 2 * (n ^ 2 + (n ^ 2)⁻¹) := by
      rw [h3]
      ring
    rw [h4]
    field_simp
    ring

/-- **The edge of the hole is free** of traction. -/
theorem kirsch_traction_free (ha : a ≠ 0) (hmu : mu ≠ 0) (h : lam + mu ≠ 0)
    (hx : complexCoord x = a * exp (θ * I)) (S : ℝ) :
    planeTraction lam mu (kolosovDisp lam mu (kirschPhi S a) (kirschPsi S a)) x (exp (θ * I))
      = 0 := by
  obtain ⟨hz, h1, h2⟩ := kirsch_boundary ha hx S
  rw [planeTraction_kolosovDisp_eq_zero_iff hmu h differentiableOn_kirsch.1
    differentiableOn_kirsch.2 isOpen_compl_singleton hz (normal_facts θ).1, h2, ← h1]
  push_cast
  rfl

/-- **The stress along the edge of the hole** is `S (1 - 2 cos 2θ)`. It is `σ_θθ`, the stress on
the surface element with the normal `(-sin θ, cos θ)`, in that direction. -/
theorem kirsch_hoop_stress (ha : a ≠ 0) (hmu : mu ≠ 0) (h : lam + mu ≠ 0)
    (hx : complexCoord x = a * exp (θ * I)) (S : ℝ) :
    let u := kolosovDisp lam mu (kirschPhi S a) (kirschPsi S a)
    stress lam mu u x 0 0 * Real.sin θ ^ 2
        - 2 * stress lam mu u x 0 1 * Real.cos θ * Real.sin θ
        + stress lam mu u x 1 1 * Real.cos θ ^ 2
      = S * (1 - 2 * Real.cos (2 * θ)) := by
  intro u
  obtain ⟨hz, h1, h2⟩ := kirsch_boundary ha hx S
  obtain ⟨h00, h11, h01, -⟩ := stress_kolosovDisp hmu h (differentiableOn_kirsch (S := S)).1
    (differentiableOn_kirsch (a := a)).2 isOpen_compl_singleton (x := x) hz
  rw [h00, h11, h01]
  set Ψ := kolosovPsi (kirschPhi S a) (kirschPsi S a) (complexCoord x)
  set c := (deriv (kirschPhi S a) (complexCoord x)).re
  have h3 : exp (θ * I) ^ 2 = (Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * I := by
    rw [ofReal_cos, ofReal_sin, ← exp_mul_I, ← exp_natCast_mul]
    push_cast
    ring_nf
  have h4 := congrArg re h2
  rw [h3, ofReal_re, mul_re, add_re, add_im, ofReal_re, ofReal_im, re_ofReal_mul,
    im_ofReal_mul, I_re, I_im, Real.cos_two_mul', Real.sin_two_mul] at h4
  rw [Real.cos_two_mul'] at h1 ⊢
  linear_combination h4 + h1 + 2 * c * Real.sin_sq_add_cos_sq θ

/-- **Far from the hole** the stress tends to the tension `S` along `x`. -/
theorem tendsto_kirsch_stress (hmu : mu ≠ 0) (h : lam + mu ≠ 0) (S a : ℝ) :
    let σ := fun (i j : Fin 3) (z : ℂ) =>
      stress lam mu (kolosovDisp lam mu (kirschPhi S a) (kirschPsi S a)) ![0, z.re, z.im, 0] i j
    Tendsto (σ 0 0) (cocompact ℂ) (𝓝 S) ∧ Tendsto (σ 1 1) (cocompact ℂ) (𝓝 0)
      ∧ Tendsto (σ 0 1) (cocompact ℂ) (𝓝 0) := by
  intro σ
  have hinv : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  have hΦ : Tendsto (fun z : ℂ => (S : ℂ) / 4 * (1 - 2 * a ^ 2 * z⁻¹ ^ 2)) (cocompact ℂ)
      (𝓝 ((S : ℂ) / 4 * (1 - 2 * a ^ 2 * 0 ^ 2))) :=
    (((hinv.pow 2).const_mul _).const_sub _).const_mul _
  have hfirst : Tendsto (fun z : ℂ => conj z * (S * a ^ 2 * z⁻¹ ^ 3)) (cocompact ℂ) (𝓝 0) := by
    have h1 : Tendsto (fun z : ℂ => ‖(S : ℂ) * a ^ 2‖ * ‖z⁻¹‖ ^ 2) (cocompact ℂ) (𝓝 0) := by
      have := (hinv.norm.pow 2).const_mul ‖(S : ℂ) * a ^ 2‖
      rwa [norm_zero, zero_pow two_ne_zero, mul_zero] at this
    refine squeeze_zero_norm (fun z => ?_) h1
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
    refine le_of_eq ?_
    rw [Complex.norm_mul, norm_conj, Complex.norm_mul, norm_pow, norm_inv]
    field_simp
  have hΨ : Tendsto (fun z : ℂ => conj z * (S * a ^ 2 * z⁻¹ ^ 3)
      + -((S : ℂ) / 2) * (1 - a ^ 2 * z⁻¹ ^ 2 + 3 * a ^ 4 * z⁻¹ ^ 4)) (cocompact ℂ)
      (𝓝 (0 + -((S : ℂ) / 2) * (1 - a ^ 2 * 0 ^ 2 + 3 * a ^ 4 * 0 ^ 4))) :=
    hfirst.add (((((hinv.pow 2).const_mul _).const_sub _).add
      ((hinv.pow 4).const_mul _)).const_mul _)
  have hne : ∀ᶠ z : ℂ in cocompact ℂ, z ≠ 0 :=
    (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact
  have hσ : ∀ᶠ z in cocompact ℂ,
      σ 0 0 z = 2 * ((S : ℂ) / 4 * (1 - 2 * a ^ 2 * z⁻¹ ^ 2)).re
          - (conj z * (S * a ^ 2 * z⁻¹ ^ 3)
            + -((S : ℂ) / 2) * (1 - a ^ 2 * z⁻¹ ^ 2 + 3 * a ^ 4 * z⁻¹ ^ 4)).re
        ∧ σ 1 1 z = 2 * ((S : ℂ) / 4 * (1 - 2 * a ^ 2 * z⁻¹ ^ 2)).re
          + (conj z * (S * a ^ 2 * z⁻¹ ^ 3)
            + -((S : ℂ) / 2) * (1 - a ^ 2 * z⁻¹ ^ 2 + 3 * a ^ 4 * z⁻¹ ^ 4)).re
        ∧ σ 0 1 z = (conj z * (S * a ^ 2 * z⁻¹ ^ 3)
            + -((S : ℂ) / 2) * (1 - a ^ 2 * z⁻¹ ^ 2 + 3 * a ^ 4 * z⁻¹ ^ 4)).im := by
    filter_upwards [hne] with z hz
    have hc : complexCoord ![0, z.re, z.im, 0] = z := by simp [complexCoord_apply]
    obtain ⟨h00, h11, h01, -⟩ := stress_kolosovDisp hmu h (differentiableOn_kirsch (S := S)).1
      (differentiableOn_kirsch (a := a)).2 isOpen_compl_singleton
      (x := ![0, z.re, z.im, 0]) (by rwa [hc])
    rw [hc, (hasDerivAt_kirschPhi hz).deriv, kolosovPsi_kirsch hz] at h00 h11
    rw [hc, kolosovPsi_kirsch hz] at h01
    simp only [inv_pow]
    exact ⟨h00, h11, h01⟩
  have hre := (continuous_re.tendsto _).comp hΦ
  have hre' := (continuous_re.tendsto _).comp hΨ
  have him := (continuous_im.tendsto _).comp hΨ
  refine ⟨?_, ?_, ?_⟩
  · have := ((hre.const_mul 2).sub hre').congr' (hσ.mono fun z hz => hz.1.symm)
    convert this using 2
    simp
    ring
  · have := ((hre.const_mul 2).add hre').congr' (hσ.mono fun z hz => hz.2.1.symm)
    convert this using 2
    simp
    ring
  · have := him.congr' (hσ.mono fun z hz => hz.2.2.symm)
    convert this using 2
    simp

/-! ### Antiplane shear -/

/-- The potential `τ (z - a²/z)` of a round hole in antiplane shear `σ_yz = τ`. -/
noncomputable def holeShear (τ a : ℝ) (z : ℂ) : ℂ := τ * (z - a ^ 2 * z⁻¹)

private theorem hasDerivAt_holeShear (hz : z ≠ 0) :
    HasDerivAt (holeShear τ a) (τ * (1 + a ^ 2 * (z ^ 2)⁻¹)) z := by
  refine (((hasDerivAt_id z).sub ((hasDerivAt_inv hz).const_mul ((a : ℂ) ^ 2))).const_mul
    (τ : ℂ)).congr_deriv ?_
  ring

private theorem antiplaneStress_holeShear (hmu : mu ≠ 0) (hx : complexCoord x ≠ 0) :
    antiplaneStress lam mu (fun w => (holeShear τ a w).im / mu) x
      = τ * (1 + a ^ 2 * (complexCoord x ^ 2)⁻¹) :=
  antiplaneStress_im hmu (hasDerivAt_holeShear hx)

/-- The sheared body with the hole is in equilibrium. -/
theorem isEquilibriumAt_holeShear (hx : complexCoord x ≠ 0) (lam mu τ a : ℝ) :
    IsEquilibriumAt lam mu (antiplane fun w => (holeShear τ a w).im / mu) x :=
  isEquilibriumAt_antiplane_im (s := {0}ᶜ)
    (fun _ hw => (hasDerivAt_holeShear hw).differentiableAt.differentiableWithinAt)
    isOpen_compl_singleton hx mu

/-- The edge of the hole is free: `σ_xz n_x + σ_yz n_y = 0`. -/
theorem holeShear_traction_free (ha : a ≠ 0) (hmu : mu ≠ 0)
    (hx : complexCoord x = a * exp (θ * I)) (τ : ℝ) :
    (antiplaneStress lam mu (fun w => (holeShear τ a w).im / mu) x * exp (θ * I)).im = 0 := by
  obtain ⟨-, h2, -⟩ := normal_facts θ
  set n := exp (θ * I) with hn
  have hn0 : n ≠ 0 := exp_ne_zero _
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha
  have h : antiplaneStress lam mu (fun w => (holeShear τ a w).im / mu) x * n
      = τ * (n + conj n) := by
    rw [antiplaneStress_holeShear hmu (hx ▸ mul_ne_zero ha' hn0), h2, hx]
    field_simp
  rw [h, add_conj, ← ofReal_mul, ofReal_im]

/-- Far from the hole the stress is the shear `σ_yz = τ`, `σ_xz = 0`. -/
theorem tendsto_holeShear_stress (hmu : mu ≠ 0) (lam τ a : ℝ) :
    Tendsto (fun z : ℂ => antiplaneStress lam mu (fun w => (holeShear τ a w).im / mu)
      ![0, z.re, z.im, 0]) (cocompact ℂ) (𝓝 τ) := by
  have hinv : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  have h : Tendsto (fun z : ℂ => (τ : ℂ) * (1 + a ^ 2 * z⁻¹ ^ 2)) (cocompact ℂ)
      (𝓝 ((τ : ℂ) * (1 + a ^ 2 * 0 ^ 2))) :=
    (((hinv.pow 2).const_mul _).const_add _).const_mul _
  rw [zero_pow two_ne_zero, mul_zero, add_zero, mul_one] at h
  refine h.congr' ?_
  filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz
  have hc : complexCoord ![0, z.re, z.im, 0] = z := by simp [complexCoord_apply]
  rw [antiplaneStress_holeShear hmu (by rwa [hc]), hc, inv_pow]

/-- **The stress concentration in antiplane shear** is `2`: at the point `(a, 0)` of the hole the
stress is `2 τ`. -/
theorem holeShear_stress_pole (ha : a ≠ 0) (hmu : mu ≠ 0) (hx : complexCoord x = a) (lam τ : ℝ) :
    antiplaneStress lam mu (fun w => (holeShear τ a w).im / mu) x = 2 * τ := by
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha
  rw [antiplaneStress_holeShear hmu (hx ▸ ha'), hx]
  field_simp
  ring

end PhysicsMath.Elasticity.Statics
