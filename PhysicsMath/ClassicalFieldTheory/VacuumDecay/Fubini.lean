module

public import PhysicsMath.ClassicalFieldTheory.VacuumDecay.Bounce

/-!
# The bounce of Fubini

For the potential `U = -(λ/4) φ⁴` in four dimensions the field `φ = √(8/λ) R/(r² + R²)` is a
bounce for every size `R > 0`, and all of them have the action `8π²/(3λ)`.

## Physical assumptions
The Euclidean action is an input that describes the system (see `Bounce.lean`). The potential is
unbounded below.

## Main definitions
- `quarticInverted λ`, `fubiniField λ R`

## Main results
- `isFiniteActionBounce_fubini`: it is a bounce with finite action
- `bounceAction_fubini`: the action is `8π²/(3λ)` for every `R`

## References
- S. Fubini, *A new approach to conformal invariant field theories*, Nuovo Cimento A **34**, 521
  (1976), doi 10.1007/BF02785664
-/

@[expose] public section

open MeasureTheory Set Filter Real PhysicsMath.Mathematics
  PhysicsMath.ClassicalFieldTheory.Solitons
open scoped Topology ContDiff

namespace PhysicsMath.ClassicalFieldTheory.VacuumDecay

variable {l R : ℝ}

/-- The potential `U = -(λ/4) φ⁴`. -/
noncomputable def quarticInverted (l y : ℝ) : ℝ := -(l / 4) * y ^ 4

/-- **Fubini's field** `√(8/λ) R/(r² + R²)`. -/
noncomputable def fubiniField (l R r : ℝ) : ℝ := √(8 / l) * R / (r ^ 2 + R ^ 2)

private theorem add_pos' (hR : 0 < R) (r : ℝ) : 0 < r ^ 2 + R ^ 2 := by positivity

private theorem hasDerivAt_fubiniField (hR : 0 < R) (r : ℝ) :
    HasDerivAt (fubiniField l R) (-(2 * √(8 / l) * R * r) / (r ^ 2 + R ^ 2) ^ 2) r := by
  refine ((hasDerivAt_const r (√(8 / l) * R)).fun_div ((hasDerivAt_pow 2 r).add_const (R ^ 2))
    (add_pos' hR r).ne').congr_deriv ?_
  push_cast
  ring

private theorem deriv_fubiniField (hR : 0 < R) :
    deriv (fubiniField l R) = fun r => -(2 * √(8 / l) * R * r) / (r ^ 2 + R ^ 2) ^ 2 :=
  funext fun r => (hasDerivAt_fubiniField hR r).deriv

/-- The integral of `r⁵/(r² + R²)⁴`, which gives the action. -/
private theorem integrableOn_and_integral_pow_five (hR : 0 < R) :
    IntegrableOn (fun r : ℝ => r ^ 5 / (r ^ 2 + R ^ 2) ^ 4) (Ioi 0) ∧
      ∫ r in Ioi (0 : ℝ), r ^ 5 / (r ^ 2 + R ^ 2) ^ 4 = (6 * R ^ 2)⁻¹ := by
  set F : ℝ → ℝ := fun r => (6 * R ^ 2)⁻¹ * (r ^ 2 / (r ^ 2 + R ^ 2)) ^ 3 with hF
  have hd : ∀ r ∈ Ici (0 : ℝ), HasDerivAt F (r ^ 5 / (r ^ 2 + R ^ 2) ^ 4) r := by
    intro r _
    have h := (((hasDerivAt_pow 2 r).fun_div ((hasDerivAt_pow 2 r).add_const (R ^ 2))
      (add_pos' hR r).ne').fun_pow 3).const_mul (6 * R ^ 2)⁻¹
    refine h.congr_deriv ?_
    have := (add_pos' hR r).ne'
    have := hR.ne'
    push_cast
    field_simp
    ring
  have hlim : Tendsto F atTop (𝓝 (6 * R ^ 2)⁻¹) := by
    have h1 : Tendsto (fun r : ℝ => 1 - R ^ 2 * (r ^ 2 + R ^ 2)⁻¹) atTop (𝓝 (1 - R ^ 2 * 0)) :=
      ((tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero)).inv_tendsto_atTop
        |>.const_mul _).const_sub 1
    have h2 := (h1.pow 3).const_mul (6 * R ^ 2)⁻¹
    rw [mul_zero, sub_zero, one_pow, mul_one] at h2
    refine h2.congr fun r => ?_
    have := (add_pos' hR r).ne'
    have e : 1 - R ^ 2 * (r ^ 2 + R ^ 2)⁻¹ = r ^ 2 / (r ^ 2 + R ^ 2) := by
      field_simp
      ring
    rw [e]
  have hnn : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ r ^ 5 / (r ^ 2 + R ^ 2) ^ 4 := fun r (hr : 0 < r) =>
    div_nonneg (pow_nonneg hr.le _) (pow_nonneg (add_pos' hR r).le _)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hnn hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hnn hlim]
  simp [hF]

private theorem integrable_kinetic_fubini (hR : 0 < R) :
    IntegrableOn (fun r => r ^ (4 - 1) * deriv (fubiniField l R) r ^ 2) (Ioi 0) := by
  refine Integrable.congr (((integrableOn_and_integral_pow_five hR).1).const_mul
    (4 * √(8 / l) ^ 2 * R ^ 2)) (Eventually.of_forall fun r => ?_)
  simp only [deriv_fubiniField hR]
  have := (add_pos' hR r).ne'
  field_simp
  ring

private theorem integrable_potential_fubini (hR : 0 < R) :
    IntegrableOn (fun r => r ^ (4 - 1) * quarticInverted l (fubiniField l R r)) (Ioi 0) := by
  have hd : ∀ r ∈ Ici (0 : ℝ), HasDerivAt
      (fun r => -(3 * r ^ 2 + R ^ 2) / (12 * (r ^ 2 + R ^ 2) ^ 3))
      (r ^ 3 / (r ^ 2 + R ^ 2) ^ 4) r := by
    intro r _
    have hA := (add_pos' hR r).ne'
    have h := (((hasDerivAt_pow 2 r).const_mul 3).add_const (R ^ 2)).neg.fun_div
      ((((hasDerivAt_pow 2 r).add_const (R ^ 2)).fun_pow 3).const_mul 12)
      (mul_ne_zero (by norm_num) (pow_ne_zero 3 hA))
    refine h.congr_deriv ?_
    simp only [Pi.neg_apply]
    push_cast
    field_simp
    ring
  have hlim : Tendsto (fun r : ℝ => -(3 * r ^ 2 + R ^ 2) / (12 * (r ^ 2 + R ^ 2) ^ 3)) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => (r ^ 2 + R ^ 2)⁻¹) atTop (𝓝 0) :=
      (tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero)).inv_tendsto_atTop
    have h2 := ((h1.pow 2).const_mul (-(1 / 4 : ℝ))).add ((h1.pow 3).const_mul (R ^ 2 / 6))
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h2
    refine h2.congr fun r => ?_
    have := (add_pos' hR r).ne'
    field_simp
    ring
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd (fun r (hr : 0 < r) =>
    div_nonneg (pow_nonneg hr.le _) (pow_nonneg (add_pos' hR r).le _)) hlim
  refine Integrable.congr (hi.const_mul (-(l / 4) * √(8 / l) ^ 4 * R ^ 4))
    (Eventually.of_forall fun r => ?_)
  have := (add_pos' hR r).ne'
  simp only [quarticInverted, fubiniField]
  field_simp

/-- **Fubini's field is a bounce** of the potential `-(λ/4) φ⁴` in four dimensions, for every size
`R`. -/
theorem isFiniteActionBounce_fubini (hl : 0 < l) (hR : 0 < R) :
    IsFiniteActionBounce 4 (quarticInverted l) 0 (fubiniField l R) := by
  have hs : √(8 / l) ^ 2 = 8 / l := sq_sqrt (by positivity)
  have hU : ∀ y, HasDerivAt (quarticInverted l) (-l * y ^ 3) y := by
    intro y
    refine ((hasDerivAt_pow 4 y).const_mul (-(l / 4))).congr_deriv ?_
    push_cast
    ring
  have hC : ContDiff ℝ 2 (fubiniField l R) :=
    contDiff_const.div ((contDiff_id.pow 2).add contDiff_const) fun r => (add_pos' hR r).ne'
  refine ⟨⟨fun y => (hU y).differentiableAt, by simp [quarticInverted], hC, fun r hr => ?_, ?_, ?_,
    ⟨0, le_rfl, ?_⟩⟩, integrable_kinetic_fubini hR, integrable_potential_fubini hR⟩
  · have hA := (add_pos' hR r).ne'
    have h2 : HasDerivAt (fun r => -(2 * √(8 / l) * R * r) / (r ^ 2 + R ^ 2) ^ 2)
        (-(2 * √(8 / l) * R) / (r ^ 2 + R ^ 2) ^ 2
          + 8 * √(8 / l) * R * r ^ 2 / (r ^ 2 + R ^ 2) ^ 3) r := by
      refine ((((hasDerivAt_id r).const_mul (2 * √(8 / l) * R)).neg).fun_div
        (((hasDerivAt_pow 2 r).add_const (R ^ 2)).fun_pow 2) (pow_ne_zero 2 hA)).congr_deriv ?_
      simp only [Pi.neg_apply, id_eq]
      push_cast
      field_simp
      ring
    rw [deriv_fubiniField hR, h2.deriv, (hU _).deriv, fubiniField]
    have h3 : √(8 / l) ^ 3 = 8 / l * √(8 / l) := by rw [pow_succ, hs]
    rw [div_pow, mul_pow, h3]
    have := hr.ne'
    have := hl.ne'
    push_cast
    field_simp
    ring
  · simp [deriv_fubiniField hR]
  · have h1 : Tendsto (fun r : ℝ => r ^ 2 + R ^ 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero)
    exact h1.const_div_atTop _
  · have h0 : √(8 / l) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
    exact div_ne_zero (mul_ne_zero h0 hR.ne') (add_pos' hR 0).ne'

/-- **The action of Fubini's bounce is `8π²/(3λ)`**, for every size `R`. -/
theorem bounceAction_fubini (hl : 0 < l) (hR : 0 < R) :
    bounceAction 4 (quarticInverted l) (fubiniField l R) = 8 * π ^ 2 / (3 * l) := by
  have h := isFiniteActionBounce_fubini hl hR
  rw [h.bounceAction_eq (by norm_num), gradientEnergy_radialField h.toIsBounce.differentiable]
  have hs : √(8 / l) ^ 2 = 8 / l := sq_sqrt (by positivity)
  have hI : ∫ r in Ioi (0 : ℝ), r ^ (4 - 1) * deriv (fubiniField l R) r ^ 2 = 16 / (3 * l) := by
    have e : ∫ r in Ioi (0 : ℝ), r ^ (4 - 1) * deriv (fubiniField l R) r ^ 2
        = ∫ r in Ioi (0 : ℝ), 4 * √(8 / l) ^ 2 * R ^ 2 * (r ^ 5 / (r ^ 2 + R ^ 2) ^ 4) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
      simp only [deriv_fubiniField hR]
      have := (add_pos' hR r).ne'
      field_simp
      ring
    rw [e, integral_const_mul, (integrableOn_and_integral_pow_five hR).2, hs]
    have := hR.ne'
    have := hl.ne'
    field_simp
    ring
  have hV : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1) = π ^ 2 / 2 := by
    rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp),
      finrank_euclideanSpace_fin, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal (by positivity)]
    norm_num [Nat.factorial]
  rw [hI, hV]
  have := hl.ne'
  push_cast
  field_simp
  ring

end PhysicsMath.ClassicalFieldTheory.VacuumDecay
