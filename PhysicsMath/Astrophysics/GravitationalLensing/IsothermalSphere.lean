module

public import PhysicsMath.Astrophysics.GravitationalLensing.Fermat

/-!
# The singular isothermal sphere as a lens

The potential `ψ = θ_E |θ|` deflects every ray by the same angle `θ_E`. A source at `β` has two
images exactly for `0 < |β| < θ_E`; they are `2 θ_E` apart and have the magnifications
`1 ± θ_E/|β|`, with the sign.

## Physical assumptions
None beyond the inputs.

## Inputs
The approximation of a thin lens and small angles, and the potential `θ_E |θ|` (the matter of a
sphere with the density `∝ 1/r²`).

## Main results
- `isothermal_gradient`, `isothermal_eq_iff`
- `exists_two_isothermal_images_iff`
- `det_fderiv_isothermalLensMap`, `isothermal_magnification_outer`,
  `isothermal_magnification_inner`

## References
- P. Schneider, J. Ehlers, E. E. Falco, *Gravitational Lenses* (Springer, 1992)
-/

@[expose] public section

open Real Set Filter Complex PhysicsMath.Mathematics
open scoped Topology InnerProductSpace ComplexConjugate

namespace PhysicsMath.Astrophysics.GravitationalLensing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {β θ : E} {θE : ℝ}

/-- The potential `θ_E |θ|` of the singular isothermal sphere. -/
noncomputable def isothermalPotential (θE : ℝ) (θ : E) : ℝ := θE * ‖θ‖

/-- The deflection has the size `θ_E` everywhere. -/
theorem isothermal_gradient [CompleteSpace E] (θE : ℝ) (hθ : θ ≠ 0) :
    HasGradientAt (isothermalPotential θE) ((θE / ‖θ‖) • θ) θ := by
  have hr : 0 < ‖θ‖ := norm_pos_iff.2 hθ
  have h1 := ((hasFDerivAt_id (𝕜 := ℝ) θ).norm_sq.sqrt (pow_ne_zero 2 hr.ne')).const_mul θE
  have e : (fun x : E => θE * √(‖id x‖ ^ 2)) = isothermalPotential θE := by
    funext x
    rw [isothermalPotential, id_eq, sqrt_sq (norm_nonneg _)]
  rw [e] at h1
  rw [hasGradientAt_iff_hasFDerivAt]
  refine h1.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp [sqrt_sq hr.le]
  field_simp

/-- **The images**: for `β ≠ 0` they are at the distance `|β| + θ_E` from the lens on the side of
the source and, if `|β| < θ_E`, at the distance `θ_E - |β|` on the other side. -/
theorem isothermal_eq_iff (hθE : 0 < θE) (hθ : θ ≠ 0) (hβ : β ≠ 0) :
    θ - (θE / ‖θ‖) • θ = β ↔ θ = ((‖β‖ + θE) / ‖β‖) • β
      ∨ (‖β‖ < θE ∧ θ = ((‖β‖ - θE) / ‖β‖) • β) := by
  have hr : 0 < ‖θ‖ := norm_pos_iff.2 hθ
  have hb : 0 < ‖β‖ := norm_pos_iff.2 hβ
  have e : θ - (θE / ‖θ‖) • θ = (1 - θE / ‖θ‖) • θ := by rw [sub_smul, one_smul]
  have hnorm : ∀ t : ℝ, ‖(t / ‖β‖) • β‖ = |t| := fun t => by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_norm, div_mul_cancel₀ _ hb.ne']
  -- the lens map on the line through the source
  have hline : ∀ t : ℝ, t ≠ 0 → (t - θE * t / |t|) = ‖β‖ →
      (t / ‖β‖) • β - (θE / ‖(t / ‖β‖) • β‖) • (t / ‖β‖) • β = β := fun t ht h => by
    have e2 : (1 - θE / |t|) * (t / ‖β‖) = (t - θE * t / |t|) / ‖β‖ := by
      field_simp
    rw [hnorm, show (t / ‖β‖) • β - (θE / |t|) • (t / ‖β‖) • β
      = (1 - θE / |t|) • (t / ‖β‖) • β by rw [sub_smul, one_smul], smul_smul, e2, h,
      div_self hb.ne', one_smul]
  constructor
  · intro h
    set c := 1 - θE / ‖θ‖ with hc
    have hcθ : c • θ = β := e ▸ h
    have hc0 : c ≠ 0 := fun h0 => hβ (by rw [← hcθ, h0, zero_smul])
    have hbc : ‖β‖ = |c| * ‖θ‖ := by rw [← hcθ, norm_smul, Real.norm_eq_abs]
    have hcr : c * ‖θ‖ = ‖θ‖ - θE := by
      rw [hc, sub_mul, one_mul, div_mul_cancel₀ _ hr.ne']
    have hθ' : θ = c⁻¹ • β := by rw [← hcθ, inv_smul_smul₀ hc0]
    rcases lt_or_gt_of_ne hc0 with hneg | hpos
    · right
      rw [abs_of_neg hneg, neg_mul, hcr] at hbc
      have hlt : ‖β‖ < θE := by linarith
      refine ⟨hlt, ?_⟩
      have h1 : c⁻¹ = (‖β‖ - θE) / ‖β‖ := by
        have h2 : c * ‖θ‖ = -‖β‖ := by linarith
        have h3 : ‖β‖ - θE = -‖θ‖ := by linarith
        rw [h3, eq_div_iff hb.ne', show ‖β‖ = -(c * ‖θ‖) by linarith]
        field_simp
      rwa [h1] at hθ'
    · left
      rw [abs_of_pos hpos, hcr] at hbc
      have h1 : c⁻¹ = (‖β‖ + θE) / ‖β‖ := by
        have h3 : ‖β‖ + θE = ‖θ‖ := by linarith
        rw [h3, eq_div_iff hb.ne', show ‖β‖ = c * ‖θ‖ by linarith]
        field_simp
      rwa [h1] at hθ'
  · rintro (h | ⟨hlt, h⟩)
    · have ht : 0 < ‖β‖ + θE := add_pos hb hθE
      rw [h]
      refine hline _ ht.ne' ?_
      rw [abs_of_pos ht, mul_div_cancel_right₀ _ ht.ne']
      ring
    · have ht : ‖β‖ - θE < 0 := sub_neg.2 hlt
      rw [h]
      refine hline _ ht.ne ?_
      rw [abs_of_neg ht, div_neg, mul_div_cancel_right₀ _ ht.ne]
      ring

/-- **There are two images exactly for `0 < |β| < θ_E`** (for `β = 0` there is a ring), and they
are `2 θ_E` apart. -/
theorem exists_two_isothermal_images_iff (hθE : 0 < θE) (hβ : β ≠ 0) :
    (∃ θ₁ θ₂ : E, θ₁ ≠ θ₂ ∧ θ₁ ≠ 0 ∧ θ₂ ≠ 0 ∧ θ₁ - (θE / ‖θ₁‖) • θ₁ = β
      ∧ θ₂ - (θE / ‖θ₂‖) • θ₂ = β) ↔ ‖β‖ < θE := by
  have hb : 0 < ‖β‖ := norm_pos_iff.2 hβ
  constructor
  · rintro ⟨θ₁, θ₂, hne, h1, h2, he1, he2⟩
    by_contra hc
    have h3 := ((isothermal_eq_iff hθE h1 hβ).1 he1).resolve_right fun h => hc h.1
    have h4 := ((isothermal_eq_iff hθE h2 hβ).1 he2).resolve_right fun h => hc h.1
    exact hne (h3.trans h4.symm)
  · intro h
    have h1 : ((‖β‖ + θE) / ‖β‖) • β ≠ 0 :=
      smul_ne_zero (div_ne_zero (add_pos hb hθE).ne' hb.ne') hβ
    have h2 : ((‖β‖ - θE) / ‖β‖) • β ≠ 0 :=
      smul_ne_zero (div_ne_zero (sub_neg.2 h).ne hb.ne') hβ
    refine ⟨_, _, fun he => ?_, h1, h2, (isothermal_eq_iff hθE h1 hβ).2 (Or.inl rfl),
      (isothermal_eq_iff hθE h2 hβ).2 (Or.inr ⟨h, rfl⟩)⟩
    have h3 := smul_left_injective ℝ hβ he
    rw [div_left_inj₀ hb.ne'] at h3
    linarith

/-- The distance of the two images is `2 θ_E`. -/
theorem norm_isothermal_images_sub (hθE : 0 ≤ θE) (hβ : β ≠ 0) :
    ‖((‖β‖ + θE) / ‖β‖) • β - ((‖β‖ - θE) / ‖β‖) • β‖ = 2 * θE := by
  have hb : 0 < ‖β‖ := norm_pos_iff.2 hβ
  have e : (‖β‖ + θE) / ‖β‖ - (‖β‖ - θE) / ‖β‖ = 2 * θE / ‖β‖ := by
    rw [div_sub_div_same]
    congr 1
    ring
  rw [← sub_smul, e, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (by linarith) hb.le), div_mul_cancel₀ _ hb.ne']

/-! ### Magnification -/

/-- The lens map of the plane, `z ↦ z - θ_E z/|z|`. -/
noncomputable def isothermalLensMap (θE : ℝ) (z : ℂ) : ℂ := z - (θE / ‖z‖) • z

/-- The determinant of the lens map is `1 - θ_E/|θ|`. -/
theorem det_fderiv_isothermalLensMap (θE : ℝ) {z : ℂ} (hz : z ≠ 0) :
    (fderiv ℝ (isothermalLensMap θE) z).det = 1 - θE / ‖z‖ := by
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hrc : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have h1 := ((hasFDerivAt_id (𝕜 := ℝ) z).norm_sq.sqrt (pow_ne_zero 2 hr.ne'))
  have e : (fun x : ℂ => √(‖id x‖ ^ 2)) = fun x => ‖x‖ := by
    funext x
    rw [id_eq, sqrt_sq (norm_nonneg _)]
  rw [e] at h1
  have h2 := (hasFDerivAt_id (𝕜 := ℝ) z).sub
    (((hasDerivAt_inv hr.ne').comp_hasFDerivAt z h1).const_mul θE |>.smul
      (hasFDerivAt_id (𝕜 := ℝ) z))
  have e2 : (id - (fun y => θE * ((fun x : ℝ => x⁻¹) ∘ fun x : ℂ => ‖x‖) y) • id : ℂ → ℂ)
      = isothermalLensMap θE := by
    funext x
    simp only [Pi.sub_apply, id_eq, Pi.smul_apply', Function.comp_apply, isothermalLensMap,
      div_eq_mul_inv]
  rw [e2] at h2
  have h3 : HasFDerivAt (isothermalLensMap θE)
      (conjugateLinearMap ((1 - θE / (2 * ‖z‖) : ℝ) : ℂ)
        ((θE / (2 * ‖z‖ ^ 3) : ℝ) * z ^ 2)) z := by
    refine h2.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    have hinner : (⟪z, w⟫_ℝ : ℂ) = (conj z * w + z * conj w) / 2 := by
      have hi : ⟪z, w⟫_ℝ = (w * conj z).re := Complex.inner z w
      rw [hi, re_eq_add_conj, map_mul, conj_conj]
      ring
    have hzz : z * conj z = (‖z‖ : ℂ) ^ 2 := mul_conj' z
    simp only [sub_apply, add_apply, smul_apply,
      ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      conjugateLinearMap_apply, Function.comp_apply, id_eq, sqrt_sq hr.le, real_smul,
      smul_eq_mul, nsmul_eq_mul]
    push_cast
    rw [hinner]
    field_simp
    linear_combination (w * θE : ℂ) * hzz
  rw [h3.fderiv, det_conjugateLinearMap, Complex.norm_real, norm_mul, Complex.norm_real,
    norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, mul_pow, sq_abs]
  have := hr.ne'
  field_simp
  ring

/-- The outer image has the magnification `1 + θ_E/|β|`. -/
theorem isothermal_magnification_outer (hθE : 0 ≤ θE) {b : ℂ} (hb : b ≠ 0) :
    ((fderiv ℝ (isothermalLensMap θE) (((‖b‖ + θE) / ‖b‖) • b)).det)⁻¹ = 1 + θE / ‖b‖ := by
  have hb0 : 0 < ‖b‖ := norm_pos_iff.2 hb
  have ht : 0 < ‖b‖ + θE := add_pos_of_pos_of_nonneg hb0 hθE
  have hn : ‖((‖b‖ + θE) / ‖b‖) • b‖ = ‖b‖ + θE := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ht hb0), div_mul_cancel₀ _ hb0.ne']
  rw [det_fderiv_isothermalLensMap θE (smul_ne_zero (div_ne_zero ht.ne' hb0.ne') hb), hn,
    one_sub_div ht.ne', add_sub_cancel_right, inv_div, add_div, div_self hb0.ne']

/-- The inner image has the magnification `1 - θ_E/|β|`, which is negative. -/
theorem isothermal_magnification_inner {b : ℂ} (hb : b ≠ 0) (h : ‖b‖ < θE) :
    ((fderiv ℝ (isothermalLensMap θE) (((‖b‖ - θE) / ‖b‖) • b)).det)⁻¹ = 1 - θE / ‖b‖ := by
  have hb0 : 0 < ‖b‖ := norm_pos_iff.2 hb
  have ht : ‖b‖ - θE < 0 := sub_neg.2 h
  have hn : ‖((‖b‖ - θE) / ‖b‖) • b‖ = θE - ‖b‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_neg (div_neg_of_neg_of_pos ht hb0), neg_mul,
      div_mul_cancel₀ _ hb0.ne', neg_sub]
  have ht' : θE - ‖b‖ ≠ 0 := (sub_pos.2 h).ne'
  have e : θE - ‖b‖ - θE = -‖b‖ := by ring
  rw [det_fderiv_isothermalLensMap θE (smul_ne_zero (div_ne_zero ht.ne hb0.ne') hb), hn,
    one_sub_div ht', e, inv_div, div_neg, sub_div, div_self hb0.ne', neg_sub]

end PhysicsMath.Astrophysics.GravitationalLensing
