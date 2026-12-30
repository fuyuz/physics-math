module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhysicsMath.Astrophysics.GravitationalLensing.PointLens
public import PhysicsMath.Mathematics.MountainPass

/-!
# The principle of Fermat for gravitational lenses

For a thin lens with a potential `ψ` on the plane of the sky the lens equation is
`β = θ - ∇ψ(θ)`. Its solutions, the images of a source at `β`, are exactly the critical points of
the Fermat potential `(θ - β)²/2 - ψ(θ)`, which is proportional to the arrival time up to a
constant. For a point lens, `ψ = θ_E² ln |θ|`, the outer image is the minimum and the inner one a
saddle, and light arrives later through the inner one by an amount proportional to
`½ y √(y² + 4) + ln((√(y² + 4) + y)/(√(y² + 4) - y))`, `y = |β|/θ_E` (Refsdal).

## Physical assumptions
None beyond the inputs.

## Inputs
The approximation of a thin lens and small angles: the lens equation `β = θ - ∇ψ(θ)`, and the
arrival time, a constant times the Fermat potential.

## Main definitions
- `fermatPotential β ψ θ`

## Main results
- `fderiv_fermatPotential_eq_zero_iff`: images are the critical points
- `exists_min_fermatPotential`: for a bounded deflection there is a minimum, hence an image
- `exists_image_not_isLocalMin`: with several nondegenerate images one is not a minimum
- `pointPotential_gradient`, `fermatPotential_outer_le`
- `inner_image_radial`, `inner_image_circle`, `not_isLocalExtr_inner_image`: the saddle
- `fermatPotential_delay`

## Not covered
The theorem of the odd number of images.

## References
- S. Refsdal, *On the Possibility of Determining Hubble's Parameter and the Masses of Galaxies from
  the Gravitational Lens Effect*, Mon. Not. R. Astron. Soc. 128, 307 (1964)
- P. Schneider, J. Ehlers, E. E. Falco, *Gravitational Lenses* (Springer, 1992)
-/

@[expose] public section

open Real Set Filter PhysicsMath.Mathematics
open scoped Topology InnerProductSpace

namespace PhysicsMath.Astrophysics.GravitationalLensing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {β θ g w : E} {ψ : E → ℝ}
  {θE : ℝ}

/-- The **Fermat potential** `‖θ - β‖²/2 - ψ(θ)`. -/
noncomputable def fermatPotential (β : E) (ψ : E → ℝ) (θ : E) : ℝ := ‖θ - β‖ ^ 2 / 2 - ψ θ

section Gradient

variable [CompleteSpace E]

theorem hasGradientAt_fermatPotential (h : HasGradientAt ψ g θ) :
    HasGradientAt (fermatPotential β ψ) (θ - β - g) θ := by
  have h1 := (((hasFDerivAt_id θ).sub_const β).norm_sq).const_mul (1 / 2 : ℝ)
  have h2 := h1.sub h.hasFDerivAt
  have e : (fun x => 1 / 2 * ‖id x - β‖ ^ 2) - ψ = fermatPotential β ψ := by
    funext x
    simp only [Pi.sub_apply, id_eq, fermatPotential]
    ring
  rw [e] at h2
  rw [hasGradientAt_iff_hasFDerivAt]
  refine h2.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp

/-- **The principle of Fermat**: the images of a source at `β`, the solutions of the lens equation
`β = θ - ∇ψ(θ)`, are exactly the critical points of the Fermat potential. -/
theorem fderiv_fermatPotential_eq_zero_iff (h : HasGradientAt ψ g θ) :
    fderiv ℝ (fermatPotential β ψ) θ = 0 ↔ β = θ - g := by
  rw [(hasGradientAt_fermatPotential h).hasFDerivAt.fderiv, map_eq_zero_iff _
    (InnerProductSpace.toDual ℝ E).injective, sub_sub, sub_eq_zero, eq_sub_iff_add_eq, eq_comm,
    add_comm]

/-- For a bounded deflection the Fermat potential tends to infinity far from the lens. -/
theorem tendsto_fermatPotential_cocompact [FiniteDimensional ℝ E] {G : E → E}
    (hψ : ∀ x, HasGradientAt ψ (G x) x) {M : ℝ} (hM : ∀ x, ‖G x‖ ≤ M) (β : E) :
    Tendsto (fermatPotential β ψ) (cocompact E) atTop := by
  have hproper : ProperSpace E := FiniteDimensional.proper ℝ E
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hlip : ∀ x, ψ x ≤ ψ 0 + M * ‖x‖ := fun x => by
    have h := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := ψ) (C := M)
      (fun z _ => (hψ z).hasFDerivAt.hasFDerivWithinAt)
      (fun z _ => by
        rw [LinearIsometryEquiv.norm_map]
        exact hM z) (mem_univ 0) (mem_univ x)
    rw [sub_zero, Real.norm_eq_abs] at h
    have := (le_abs_self _).trans h
    linarith
  have hn : Tendsto (fun x : E => ‖x‖) (cocompact E) atTop := tendsto_norm_cocompact_atTop
  have hlin : Tendsto (fun x : E => ‖x‖ / 2 - (‖β‖ + M)) (cocompact E) atTop :=
    tendsto_atTop_add_const_right _ _ (hn.atTop_div_const two_pos)
  have h := tendsto_atTop_add_const_right _ (-ψ 0) (hn.atTop_mul_atTop₀ hlin)
  refine tendsto_atTop_mono (fun x => ?_) h
  have h1 : (‖x‖ - ‖β‖) ^ 2 ≤ ‖x - β‖ ^ 2 := by
    rw [← sq_abs (‖x‖ - ‖β‖)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le x β) 2
  have h2 := hlip x
  unfold fermatPotential
  nlinarith [sq_nonneg ‖β‖]

/-- **For a bounded deflection there is an image**: if `‖∇ψ‖ ≤ M` everywhere, the Fermat potential
has a minimum, and the point where it is attained solves the lens equation. -/
theorem exists_min_fermatPotential [FiniteDimensional ℝ E] {G : E → E}
    (hψ : ∀ x, HasGradientAt ψ (G x) x) {M : ℝ} (hM : ∀ x, ‖G x‖ ≤ M) (β : E) :
    ∃ θ, (∀ x, fermatPotential β ψ θ ≤ fermatPotential β ψ x) ∧ β = θ - G θ := by
  have hproper : ProperSpace E := FiniteDimensional.proper ℝ E
  have hcont : Continuous (fermatPotential β ψ) :=
    continuous_iff_continuousAt.2 fun x =>
      (hasGradientAt_fermatPotential (hψ x)).hasFDerivAt.continuousAt
  obtain ⟨θ, hθ⟩ := hcont.exists_forall_le (tendsto_fermatPotential_cocompact hψ hM β)
  refine ⟨θ, hθ, (fderiv_fermatPotential_eq_zero_iff (hψ θ)).1 ?_⟩
  exact IsLocalMin.fderiv_eq_zero (Eventually.of_forall hθ)

/-- **With several images, one is not a minimum**: let the deflection `∇ψ` be bounded and
continuous, and let every image be nondegenerate (the derivative of the lens map `θ ↦ θ - ∇ψ(θ)`
is injective there). If there are two different images, then there is an image at which the Fermat
potential has no local minimum. -/
theorem exists_image_not_isLocalMin [FiniteDimensional ℝ E] {G : E → E}
    (hψ : ∀ x, HasGradientAt ψ (G x) x) (hG : Continuous G) {M : ℝ} (hM : ∀ x, ‖G x‖ ≤ M)
    (hnd : ∀ θ, β = θ - G θ →
      ∃ G' : E →L[ℝ] E, HasFDerivAt G G' θ ∧ ∀ v, v - G' v = 0 → v = 0)
    {θ₁ θ₂ : E} (h₁ : β = θ₁ - G θ₁) (h₂ : β = θ₂ - G θ₂) (hne : θ₁ ≠ θ₂) :
    ∃ θ, β = θ - G θ ∧ ¬IsLocalMin (fermatPotential β ψ) θ := by
  have himage : ∀ θ, θ - β - G θ = 0 ↔ β = θ - G θ := fun θ => by
    rw [sub_right_comm, sub_eq_zero, eq_comm]
  have hiso : ∀ θ, θ - β - G θ = 0 → ∀ᶠ x in 𝓝[≠] θ, x - β - G x ≠ 0 := fun θ h => by
    obtain ⟨G', hG', hinj⟩ := hnd θ ((himage θ).1 h)
    have hd := ((hasFDerivAt_id θ).sub_const β).sub hG'
    refine hd.eventually_ne ?_
    have hker : LinearMap.ker (ContinuousLinearMap.id ℝ E - G' : E →ₗ[ℝ] E) = ⊥ :=
      LinearMap.ker_eq_bot'.2 fun v hv => hinj v hv
    obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith _ hker
    exact ⟨K, hK⟩
  obtain ⟨θ, hθ, hmin⟩ := exists_gradient_eq_zero_not_isLocalMin
    (fun x => hasGradientAt_fermatPotential (hψ x))
    ((continuous_id.sub continuous_const).sub hG) (tendsto_fermatPotential_cocompact hψ hM β)
    hiso ((himage θ₁).2 h₁) ((himage θ₂).2 h₂) hne
  exact ⟨θ, (himage θ).1 hθ, hmin⟩

end Gradient

section

variable [CompleteSpace E]

/-! ### The point lens -/

/-- The potential `θ_E² ln |θ|` of a point lens. -/
noncomputable def pointPotential (θE : ℝ) (θ : E) : ℝ := θE ^ 2 * log ‖θ‖

/-- Its gradient is the deflection `θ_E² θ/|θ|²`. -/
theorem pointPotential_gradient (θE : ℝ) (hθ : θ ≠ 0) :
    HasGradientAt (pointPotential θE) ((θE ^ 2 / ‖θ‖ ^ 2) • θ) θ := by
  have hr : 0 < ‖θ‖ := norm_pos_iff.2 hθ
  have h1 := ((hasFDerivAt_id (𝕜 := ℝ) θ).norm_sq.log (pow_ne_zero 2 hr.ne')).const_mul
    (θE ^ 2 / 2)
  have e : (fun x : E => θE ^ 2 / 2 * log (‖id x‖ ^ 2)) = pointPotential θE := by
    funext x
    rw [pointPotential, id_eq, log_pow]
    push_cast
    ring
  rw [e] at h1
  rw [hasGradientAt_iff_hasFDerivAt]
  refine h1.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp
  ring

end

/-- The values along a ray from the lens: with `t² - b t = θ_E²`, the function
`(r - b)²/2 - θ_E² ln r` has its minimum at `r = t`. -/
private theorem radial_min {b t r : ℝ} (ht : 0 < t) (hr : 0 < r) (h : t ^ 2 - b * t = θE ^ 2) :
    (t - b) ^ 2 / 2 - θE ^ 2 * log t + (r - t) ^ 2 / 2 ≤ (r - b) ^ 2 / 2 - θE ^ 2 * log r := by
  have h1 := log_le_sub_one_of_pos (div_pos hr ht)
  rw [log_div hr.ne' ht.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg θE)
  have h3 : θE ^ 2 * (r / t - 1) = (t - b) * (r - t) := by
    rw [← h]
    field_simp
  nlinarith

private theorem image_radius_eq (θE b : ℝ) :
    imagePlus θE b ^ 2 - b * imagePlus θE b = θE ^ 2 := by
  unfold imagePlus
  linear_combination (1 / 4 : ℝ) * sq_sqrt_images θE b

/-- The inner image has the distance `s = -θ₋` from the lens, with `s² + b s = θ_E²`. -/
private theorem inner_radius_eq (θE b : ℝ) :
    (-imageMinus θE b) ^ 2 - (-b) * (-imageMinus θE b) = θE ^ 2 := by
  unfold imageMinus
  linear_combination (1 / 4 : ℝ) * sq_sqrt_images θE b

private theorem norm_smul_direction (hβ : β ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖(t / ‖β‖) • β‖ = t := by
  have hb : 0 < ‖β‖ := norm_pos_iff.2 hβ
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ht hb.le),
    div_mul_cancel₀ _ hb.ne']

private theorem sq_norm_smul_direction_sub (hβ : β ≠ 0) (t : ℝ) :
    ‖(t / ‖β‖) • β - β‖ ^ 2 = (t - ‖β‖) ^ 2 := by
  have hb : ‖β‖ ≠ 0 := norm_ne_zero_iff.2 hβ
  have e : (t / ‖β‖) • β - β = (t / ‖β‖ - 1) • β := by rw [sub_smul, one_smul]
  rw [e, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp

/-- **The outer image is the minimum** of the Fermat potential on the whole plane without the
lens. -/
theorem fermatPotential_outer_le (hθE : 0 < θE) (hβ : β ≠ 0) (hθ : θ ≠ 0) :
    fermatPotential β (pointPotential θE) ((imagePlus θE ‖β‖ / ‖β‖) • β)
      ≤ fermatPotential β (pointPotential θE) θ := by
  have ht := imagePlus_pos hθE ‖β‖
  have hr : 0 < ‖θ‖ := norm_pos_iff.2 hθ
  have h1 := radial_min ht hr (image_radius_eq θE ‖β‖)
  have h2 : (‖θ‖ - ‖β‖) ^ 2 ≤ ‖θ - β‖ ^ 2 := by
    rw [← sq_abs (‖θ‖ - ‖β‖)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le θ β) 2
  simp only [fermatPotential, pointPotential]
  rw [sq_norm_smul_direction_sub hβ, norm_smul_direction hβ ht.le]
  linarith [sq_nonneg (‖θ‖ - imagePlus θE ‖β‖)]

/-- **The inner image is a minimum along the line through source and lens** (on its side of the
lens). -/
theorem inner_image_radial (hθE : 0 < θE) (hβ : β ≠ 0) {r : ℝ} (hr : 0 < r) :
    fermatPotential β (pointPotential θE) ((imageMinus θE ‖β‖ / ‖β‖) • β)
        + (r - -imageMinus θE ‖β‖) ^ 2 / 2
      ≤ fermatPotential β (pointPotential θE) ((-r / ‖β‖) • β) := by
  have hs : 0 < -imageMinus θE ‖β‖ := neg_pos.2 (imageMinus_neg hθE ‖β‖)
  have h1 := radial_min hs hr (inner_radius_eq θE ‖β‖)
  have hn : ∀ t : ℝ, 0 ≤ t → ‖(-t / ‖β‖) • β‖ = t := fun t ht => by
    rw [neg_div, neg_smul, norm_neg, norm_smul_direction hβ ht]
  set s := -imageMinus θE ‖β‖ with hsdef
  have e : imageMinus θE ‖β‖ = -s := by rw [hsdef, neg_neg]
  simp only [fermatPotential, pointPotential]
  rw [e, hn s hs.le, hn r hr.le, sq_norm_smul_direction_sub hβ, sq_norm_smul_direction_sub hβ]
  nlinarith

/-- **and a strict maximum along the circle around the lens through it.** -/
theorem inner_image_circle (hθE : 0 < θE) (hβ : β ≠ 0) (hθ : ‖θ‖ = -imageMinus θE ‖β‖)
    (hne : θ ≠ (imageMinus θE ‖β‖ / ‖β‖) • β) :
    fermatPotential β (pointPotential θE) θ
      < fermatPotential β (pointPotential θE) ((imageMinus θE ‖β‖ / ‖β‖) • β) := by
  have hs : 0 < -imageMinus θE ‖β‖ := neg_pos.2 (imageMinus_neg hθE ‖β‖)
  have hb : 0 < ‖β‖ := norm_pos_iff.2 hβ
  set s := -imageMinus θE ‖β‖ with hsdef
  have e : imageMinus θE ‖β‖ = -s := by rw [hsdef, neg_neg]
  rw [e] at hne ⊢
  have hn : ‖(-s / ‖β‖) • β‖ = s := by
    rw [neg_div, neg_smul, norm_neg, norm_smul_direction hβ hs.le]
  -- away from the image the angle to `β` is smaller
  have hinner : -(s * ‖β‖) < ⟪θ, β⟫_ℝ := by
    have h0 : 0 < ‖θ - (-s / ‖β‖) • β‖ ^ 2 :=
      pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)) 2
    rw [norm_sub_sq_real, hn, hθ, real_inner_smul_right] at h0
    have h1 : 0 < 2 * s * (s * ‖β‖ + ⟪θ, β⟫_ℝ) / ‖β‖ := by
      refine h0.trans_eq ?_
      field_simp
      ring
    have h2 := pos_of_mul_pos_right (div_pos_iff_of_pos_right hb |>.1 h1)
      (mul_nonneg zero_le_two hs.le)
    linarith
  simp only [fermatPotential, pointPotential]
  rw [hθ, hn, sq_norm_smul_direction_sub hβ, norm_sub_sq_real, hθ]
  nlinarith

/-- **The inner image is a saddle**: in a plane it is neither a local minimum nor a local maximum
of the Fermat potential. -/
theorem not_isLocalExtr_inner_image (hθE : 0 < θE) (hβ : β ≠ 0) (hw : w ≠ 0)
    (hwβ : ⟪β, w⟫_ℝ = 0) :
    ¬IsLocalExtr (fermatPotential β (pointPotential θE))
      ((imageMinus θE ‖β‖ / ‖β‖) • β) := by
  have hs : 0 < -imageMinus θE ‖β‖ := neg_pos.2 (imageMinus_neg hθE ‖β‖)
  have hb : 0 < ‖β‖ := norm_pos_iff.2 hβ
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  set s := -imageMinus θE ‖β‖ with hsdef
  have e : imageMinus θE ‖β‖ = -s := by rw [hsdef, neg_neg]
  rintro (hmin | hmax)
  · -- along the circle the potential decreases
    set c : ℝ → E := fun a => (-(s * cos a) / ‖β‖) • β + (s * sin a / ‖w‖) • w with hc
    have hc0 : c 0 = (imageMinus θE ‖β‖ / ‖β‖) • β := by
      simp [hc, e]
    have hcont : ContinuousAt c 0 := by
      refine Continuous.continuousAt ?_
      simp only [hc]
      fun_prop
    have hnorm : ∀ a, ‖c a‖ = s := fun a => by
      have h1 : ⟪(-(s * cos a) / ‖β‖) • β, (s * sin a / ‖w‖) • w⟫_ℝ = 0 := by
        rw [real_inner_smul_left, real_inner_smul_right, hwβ, mul_zero, mul_zero]
      have h2 : ‖c a‖ ^ 2 = s ^ 2 := by
        rw [hc, norm_add_sq_real, h1, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
          Real.norm_eq_abs, sq_abs, sq_abs]
        have := hb.ne'
        have := hw0.ne'
        field_simp
        linear_combination s ^ 2 * cos_sq_add_sin_sq a
      exact (sq_eq_sq₀ (norm_nonneg _) hs.le).1 h2
    have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), fermatPotential β (pointPotential θE) (c 0)
        ≤ fermatPotential β (pointPotential θE) (c a) := by
      have h : ∀ᶠ x in 𝓝 (c 0), fermatPotential β (pointPotential θE) (c 0)
          ≤ fermatPotential β (pointPotential θE) x := by
        rw [hc0]
        exact hmin
      exact nhdsWithin_le_nhds (hcont.tendsto.eventually h)
    have hsin : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < sin a := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds pi_pos)] with a h1 h2
      exact sin_pos_of_pos_of_lt_pi h1 h2
    obtain ⟨a, h1, h2⟩ := (hev.and hsin).exists
    have hne : c a ≠ (imageMinus θE ‖β‖ / ‖β‖) • β := by
      intro h
      have h3 := congrArg (fun v => ⟪w, v⟫_ℝ) h
      simp only [hc, inner_add_right, real_inner_smul_right, real_inner_comm β w, hwβ, mul_zero,
        zero_add, real_inner_self_eq_norm_sq] at h3
      exact (mul_pos (div_pos (mul_pos hs h2) hw0) (pow_pos hw0 2)).ne' h3
    rw [hc0] at h1
    exact absurd h1 (not_le.2 (inner_image_circle hθE hβ (hnorm a) hne))
  · -- along the line it increases
    set d : ℝ → E := fun r => (-r / ‖β‖) • β with hd
    have hd0 : d s = (imageMinus θE ‖β‖ / ‖β‖) • β := by rw [hd, e]
    have hcont : ContinuousAt d s := by
      refine Continuous.continuousAt ?_
      simp only [hd]
      fun_prop
    have hev : ∀ᶠ r in 𝓝[>] s, fermatPotential β (pointPotential θE) (d r)
        ≤ fermatPotential β (pointPotential θE) (d s) := by
      have h : ∀ᶠ x in 𝓝 (d s), fermatPotential β (pointPotential θE) x
          ≤ fermatPotential β (pointPotential θE) (d s) := by
        rw [hd0]
        exact hmax
      exact nhdsWithin_le_nhds (hcont.tendsto.eventually h)
    obtain ⟨r, h1, (h2 : s < r)⟩ := (hev.and self_mem_nhdsWithin).exists
    have h3 := inner_image_radial hθE hβ (hs.trans h2)
    rw [← hsdef, ← hd0] at h3
    have h4 : 0 < (r - s) ^ 2 := pow_pos (sub_pos.2 h2) 2
    have h5 : d r = (-r / ‖β‖) • β := rfl
    rw [← h5] at h3
    linarith

/-- **The difference of the arrival times** (Refsdal): the Fermat potential of the inner image
exceeds that of the outer one by `θ_E² (½ y √(y² + 4) + ln((√(y² + 4) + y)/(√(y² + 4) - y)))`,
`y = |β|/θ_E`. -/
theorem fermatPotential_delay (hθE : 0 < θE) (hβ : β ≠ 0) :
    fermatPotential β (pointPotential θE) ((imageMinus θE ‖β‖ / ‖β‖) • β)
        - fermatPotential β (pointPotential θE) ((imagePlus θE ‖β‖ / ‖β‖) • β)
      = θE ^ 2 * (‖β‖ / θE * √((‖β‖ / θE) ^ 2 + 4) / 2
          + log ((√((‖β‖ / θE) ^ 2 + 4) + ‖β‖ / θE)
              / (√((‖β‖ / θE) ^ 2 + 4) - ‖β‖ / θE))) := by
  have ht := imagePlus_pos hθE ‖β‖
  have hs : 0 < -imageMinus θE ‖β‖ := neg_pos.2 (imageMinus_neg hθE ‖β‖)
  have hb : 0 < ‖β‖ := norm_pos_iff.2 hβ
  have hw := abs_lt_sqrt_images hθE ‖β‖
  rw [abs_norm] at hw
  have hu : √((‖β‖ / θE) ^ 2 + 4) = √(‖β‖ ^ 2 + 4 * θE ^ 2) / θE := by
    have e : (‖β‖ / θE) ^ 2 + 4 = (‖β‖ ^ 2 + 4 * θE ^ 2) / θE ^ 2 := by
      rw [div_pow]
      field_simp
    rw [e, sqrt_div (by positivity), sqrt_sq hθE.le]
  have hn : ‖(imageMinus θE ‖β‖ / ‖β‖) • β‖ = -imageMinus θE ‖β‖ := by
    rw [show imageMinus θE ‖β‖ = -(-imageMinus θE ‖β‖) by rw [neg_neg], neg_div, neg_smul,
      norm_neg, norm_smul_direction hβ hs.le, neg_neg]
  set w := √(‖β‖ ^ 2 + 4 * θE ^ 2) with hwdef
  have hw2 : w ^ 2 = ‖β‖ ^ 2 + 4 * θE ^ 2 := sq_sqrt_images θE ‖β‖
  have hratio : (w / θE + ‖β‖ / θE) / (w / θE - ‖β‖ / θE) = (w + ‖β‖) / (w - ‖β‖) := by
    rw [← add_div, ← sub_div, div_div_div_cancel_right₀ hθE.ne']
  have hlog : log ((w + ‖β‖) / (w - ‖β‖))
      = log (imagePlus θE ‖β‖) - log (-imageMinus θE ‖β‖) := by
    rw [← log_div ht.ne' hs.ne']
    congr 1
    have h1 : w - ‖β‖ ≠ 0 := (sub_pos.2 hw).ne'
    have h2 : -imageMinus θE ‖β‖ = (w - ‖β‖) / 2 := by
      rw [imageMinus, ← hwdef]
      ring
    rw [h2, imagePlus, ← hwdef]
    field_simp
    ring
  simp only [fermatPotential, pointPotential]
  rw [hu, hratio, hlog, hn, sq_norm_smul_direction_sub hβ, sq_norm_smul_direction_sub hβ,
    norm_smul_direction hβ ht.le]
  have e1 : imageMinus θE ‖β‖ = (‖β‖ - w) / 2 := by rw [imageMinus, ← hwdef]
  have e2 : imagePlus θE ‖β‖ = (‖β‖ + w) / 2 := by rw [imagePlus, ← hwdef]
  have e3 : θE ^ 2 * (‖β‖ / θE * (w / θE) / 2) = ‖β‖ * w / 2 := by
    have := hθE.ne'
    field_simp
  rw [mul_add, e3, e1, e2]
  ring

end PhysicsMath.Astrophysics.GravitationalLensing
