module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import PhysicsMath.Relativity.ClassicalTests.InfallingRay
public import PhysicsMath.Relativity.ClassicalTests.LightDeflection

/-!
# The capture of light by a black hole

A light ray from infinity with the impact parameter `b = |L/E|`, `b_c = (3√3/2) r_s`:

- `b > b_c`: it has a closest approach `r₀ > 3 r_s/2` and returns to infinity
- `b < b_c`: its radius decreases as long as it is in the exterior region, down to every `r > r_s`
- `b = b_c`: its radius tends to `3 r_s/2`, the photon sphere

Hence the cross section for capture is `π b_c² = 27 π r_s²/4`.

## Physical assumptions
- Light moves on null geodesics (`General/Postulates.lean`).

## Main definitions
- `captureImpacts rs`: the impact vectors of the captured rays
- `captureCrossSection rs`: their area

## Main results
- `exists_closestApproach`, `IsEquatorialGeodesic.returns`
- `IsEquatorialGeodesic.strictAntiOn_radius`, with `exists_infallingRay`
- `IsEquatorialGeodesic.exists_eqOn_infallingRay`
- `IsEquatorialGeodesic.tendsto_radius_photonSphere`, with `exists_infallingRay_critical`
- `captureImpacts_eq`, `captureCrossSection_eq`

## References
- R. M. Wald, *General Relativity*, §6.3
- C. W. Misner, K. S. Thorne, J. A. Wheeler, *Gravitation* (Freeman, 1973)
-/

@[expose] public section

open Real Set Filter Metric MeasureTheory
open PhysicsMath.Relativity.General PhysicsMath.Relativity.BlackHoles
open scoped Topology ENNReal

namespace PhysicsMath.Relativity.ClassicalTests

variable {rs b l₀ l₁ : ℝ} {hrs : 0 ≤ rs} {x y : ℝ → Fin 4 → ℝ} {s S : Set ℝ}

/-- The closest approach `3 r_s/2` belongs to the critical impact parameter. -/
theorem impactParameter_photonSphere (hrs : 0 < rs) :
    impactParameter rs (3 * rs / 2) = criticalImpact rs := by
  have e : 1 - rs / (3 * rs / 2) = (√3)⁻¹ ^ 2 := by
    rw [inv_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have := hrs.ne'
    field_simp
    ring
  rw [impactParameter, criticalImpact, e, sqrt_sq (by positivity), div_inv_eq_mul]
  ring

/-- **Above the critical impact parameter there is a closest approach** `r₀ > 3 r_s/2`. -/
theorem exists_closestApproach (hrs : 0 < rs) (hb : criticalImpact rs < b) :
    ∃ r₀, 3 * rs / 2 < r₀ ∧ impactParameter rs r₀ = b := by
  have hc0 : 0 ≤ criticalImpact rs := criticalImpact_nonneg hrs.le
  have hb0 : 0 < b := lt_of_le_of_lt hc0 hb
  have hle : 3 * rs / 2 ≤ b := by
    have h1 : (1 : ℝ) ≤ √3 := one_le_sqrt.2 (by norm_num)
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 3 / 2 * rs by positivity)
    rw [criticalImpact] at hb
    nlinarith
  have hpos : ∀ r ∈ Icc (3 * rs / 2) b, 0 < 1 - rs / r := fun r hr => by
    have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr.1
    rw [sub_pos, div_lt_one hr0]
    linarith [hr.1]
  have hcont : ContinuousOn (impactParameter rs) (Icc (3 * rs / 2) b) := by
    have h1 : ContinuousOn (fun r => 1 - rs / r) (Icc (3 * rs / 2) b) :=
      continuousOn_const.sub (continuousOn_const.div continuousOn_id fun r hr =>
        (lt_of_lt_of_le (by positivity : 0 < 3 * rs / 2) hr.1).ne')
    exact continuousOn_id.div h1.sqrt fun r hr => (sqrt_pos.2 (hpos r hr)).ne'
  have hb1 : b ≤ impactParameter rs b := by
    have h1 := hpos b ⟨hle, le_rfl⟩
    refine le_div_self hb0.le (sqrt_pos.2 h1) (sqrt_le_one.2 ?_)
    have := div_nonneg hrs.le hb0.le
    linarith
  obtain ⟨r₀, hr₀, he⟩ := intermediate_value_Icc hle hcont
    (show b ∈ Icc (impactParameter rs (3 * rs / 2)) (impactParameter rs b) from
      ⟨(impactParameter_photonSphere hrs).le.trans hb.le, hb1⟩)
  refine ⟨r₀, lt_of_le_of_ne hr₀.1 fun h => ?_, he⟩
  rw [← h, impactParameter_photonSphere hrs] at he
  exact hb.ne he

namespace IsEquatorialGeodesic

variable (h : IsEquatorialGeodesic rs hrs 0 x s)
include h

/-- `r'² = E² h(r)` with `h = 1 - b² (1 - r_s/r)/r²`. -/
theorem radial_impact {l : ℝ} (hl : l ∈ s) (h₀ : l₀ ∈ s)
    (hb : |angularMomentum x l₀| = b * |energy rs x l₀|) :
    deriv x l 1 ^ 2 = energy rs x l₀ ^ 2 * lightRadialSq rs b (x l 1) := by
  have hb2 : angularMomentum x l₀ ^ 2 = b ^ 2 * energy rs x l₀ ^ 2 := by
    rw [← sq_abs (angularMomentum x l₀), hb, mul_pow, sq_abs]
  rw [h.radial_light hl h₀, hb2, lightRadialSq]
  ring

/-- If `h(r) > 0` on `(ρ, ∞)` and the ray is there at one time, then `r'` has no zero as long as
the radius stays there. -/
private theorem deriv_radius_ne_zero {l ρ : ℝ} (hl : l ∈ s) (h₀ : l₀ ∈ s)
    (hE : energy rs x l₀ ≠ 0) (hb : |angularMomentum x l₀| = b * |energy rs x l₀|)
    (hpos : ∀ r, ρ < r → 0 < lightRadialSq rs b r) (hr : ρ < x l 1) : deriv x l 1 ≠ 0 := by
  intro h0
  have h1 := h.radial_impact hl h₀ hb
  rw [h0, zero_pow two_ne_zero, eq_comm, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact hE (pow_eq_zero_iff two_ne_zero |>.1 h1)
  · exact (hpos _ hr).ne' h1

/-- **Below the critical impact parameter the radius is monotone**: a ray that moves inwards at one
time moves inwards as long as it is in the exterior region. -/
theorem strictAntiOn_radius (h₀ : l₀ ∈ s) (hE : energy rs x l₀ ≠ 0)
    (hb : |angularMomentum x l₀| = b * |energy rs x l₀|) (hb0 : 0 ≤ b)
    (hbc : b < criticalImpact rs) (h₁ : l₁ ∈ s) (hin : deriv x l₁ 1 < 0) :
    StrictAntiOn (fun l => x l 1) s := by
  have hne : ∀ l ∈ s, deriv x l 1 ≠ 0 := fun l hl =>
    h.deriv_radius_ne_zero hl h₀ hE hb
      (fun r hr => lightRadialSq_pos_of_lt hrs hb0 hbc hr) (h.lt_radius hl)
  have hneg : ∀ l ∈ s, deriv x l 1 < 0 := fun l hl => by
    by_contra hc
    have hsub : uIcc l₁ l ⊆ s := h.isPreconnected.ordConnected.uIcc_subset h₁ hl
    obtain ⟨m, hm, h0⟩ := intermediate_value_uIcc (f := fun l => deriv x l 1)
      (fun a ha => (h.hasDerivAt_radialVelocity (hsub ha) h₀).continuousAt.continuousWithinAt)
      (show (0 : ℝ) ∈ uIcc (deriv x l₁ 1) (deriv x l 1) from
        Icc_subset_uIcc ⟨hin.le, not_lt.1 hc⟩)
    exact hne m (hsub hm) h0
  refine strictAntiOn_of_deriv_neg h.isPreconnected.ordConnected.convex
    (fun l hl => (h.hasDerivAt_radius hl).continuousAt.continuousWithinAt) fun l hl => ?_
  rw [h.isOpen.interior_eq] at hl
  rw [(h.hasDerivAt_radius hl).deriv]
  exact hneg l hl

/-- **Every infalling ray is a part of the model**: if `h > 0` on `(ρ, ∞)` and a ray with the
impact parameter `b` is at `r(λ₁) > ρ` with `r'/E < 0`, it is a copy of the infalling ray `y`,
wherever both are defined. -/
theorem exists_eqOn_infallingRay {ρ : ℝ}
    (hy : IsEquatorialGeodesic rs hrs 0 y S)
    (hyd : ∀ l ∈ S, ρ < y l 1 ∧ deriv y l 1 = -√(lightRadialSq rs b (y l 1))
      ∧ BlackHoles.energy rs y l = 1 ∧ BlackHoles.angularMomentum y l = b)
    (hyR : ∀ R, ρ < R → ∃ m ∈ S, y m 1 = R) (hb0 : 0 < b) (h₁ : l₁ ∈ s)
    (hr : ρ < x l₁ 1) (hE : energy rs x l₁ ≠ 0)
    (hb : |angularMomentum x l₁| = b * |energy rs x l₁|)
    (hin : deriv x l₁ 1 / energy rs x l₁ < 0) :
    ∃ m t₀ σ φ₀ : ℝ, σ ^ 2 = 1 ∧ EqOn x
      (copyCurve y (energy rs x l₁) (m - energy rs x l₁ * l₁) t₀ σ φ₀)
      (s ∩ (fun l => energy rs x l₁ * l + (m - energy rs x l₁ * l₁)) ⁻¹' S) := by
  set E := energy rs x l₁ with hEdef
  set L := angularMomentum x l₁ with hLdef
  obtain ⟨m, hm, hym⟩ := hyR _ hr
  obtain ⟨-, hyp, hyE, hyL⟩ := hyd m hm
  have hbL : L ^ 2 = b ^ 2 * E ^ 2 := by rw [← sq_abs L, hb, mul_pow, sq_abs]
  have hp : deriv x l₁ 1 = E * deriv y m 1 := by
    have h1 := h.radial_impact h₁ h₁ hb
    rw [← hEdef] at h1
    have h2 : √(lightRadialSq rs b (x l₁ 1)) = -(deriv x l₁ 1 / E) := by
      have h3 : lightRadialSq rs b (x l₁ 1) = (-(deriv x l₁ 1 / E)) ^ 2 := by
        rw [neg_sq, div_pow, h1, mul_div_cancel_left₀ _ (pow_ne_zero 2 hE)]
      rw [h3, sqrt_sq (neg_nonneg.2 hin.le)]
    rw [hyp, hym, h2, neg_neg, mul_div_cancel₀ _ hE]
  have hσ : (L / (E * b)) ^ 2 = 1 := by
    rw [div_pow, hbL, mul_pow, mul_comm (E ^ 2),
      div_self (mul_ne_zero (pow_ne_zero 2 hb0.ne') (pow_ne_zero 2 hE))]
  refine ⟨m, _, _, _, hσ, h.eqOn_copy hy (k := E) (σ := L / (E * b)) (m := m) hE hσ h₁ hm
    hym.symm hp (by rw [hyE, mul_one]) ?_⟩
  rw [hyL, ← hLdef]
  have := hb0.ne'
  field_simp

/-- A ray with `b = b_c` that is outside the photon sphere once is outside it as long as it is
defined. -/
theorem photonSphere_lt_radius (hrs0 : 0 < rs) (h₀ : l₀ ∈ s)
    (hb : |angularMomentum x l₀| = criticalImpact rs * |energy rs x l₀|) (h₁ : l₁ ∈ s)
    (hr : 3 * rs / 2 < x l₁ 1) : ∀ l ∈ s, 3 * rs / 2 < x l 1 := by
  intro l hl
  by_contra hc
  have hsub : uIcc l l₁ ⊆ s := h.isPreconnected.ordConnected.uIcc_subset hl h₁
  obtain ⟨m, hm, h0⟩ := intermediate_value_uIcc (f := fun l => x l 1)
    (fun a ha => (h.hasDerivAt_radius (hsub ha)).continuousAt.continuousWithinAt)
    (show 3 * rs / 2 ∈ uIcc (x l 1) (x l₁ 1) from Icc_subset_uIcc ⟨not_lt.1 hc, hr.le⟩)
  have h0' : x m 1 = 3 * rs / 2 := h0
  have hms := hsub hm
  have hp : deriv x m 1 = 0 := by
    have h1 := h.radial_impact hms h₀ hb
    rw [h0', lightRadialSq_critical (by positivity : 3 * rs / 2 ≠ 0), sub_self] at h1
    simpa using h1
  have hacc : radialAcceleration rs 0 (angularMomentum x m) (x m 1) = 0 := by
    rw [h0', radialAcceleration]
    have := hrs0.ne'
    field_simp
    ring
  have hconst := h.radius_const_of_equilibrium hms hp hacc l₁ h₁
  rw [hconst, h0'] at hr
  exact lt_irrefl _ hr

omit h in
/-- **At the critical impact parameter the ray spirals towards the photon sphere**: a ray with
`b = b_c` that comes from infinity has `r → 3 r_s/2`. -/
theorem tendsto_radius_photonSphere (h : IsEquatorialGeodesic rs hrs 0 x univ) (hrs0 : 0 < rs)
    (hE : energy rs x l₀ ≠ 0)
    (hb : |angularMomentum x l₀| = criticalImpact rs * |energy rs x l₀|)
    (hinf : Tendsto (fun l => x l 1) atBot atTop) :
    Tendsto (fun l => x l 1) atTop (𝓝 (3 * rs / 2)) := by
  obtain ⟨l₁, hl₁⟩ := (hinf.eventually_gt_atTop (3 * rs / 2)).exists
  have hgt : ∀ l, 3 * rs / 2 < x l 1 := fun l =>
    h.photonSphere_lt_radius hrs0 (mem_univ l₀) hb (mem_univ l₁) hl₁ l (mem_univ l)
  have hne : ∀ l, deriv x l 1 ≠ 0 := fun l =>
    h.deriv_radius_ne_zero (mem_univ l) (mem_univ l₀) hE hb
      (fun r hr => lightRadialSq_critical_pos hrs0 hr) (hgt l)
  have hcont : Continuous fun l => deriv x l 1 := continuous_iff_continuousAt.2 fun l =>
    (h.hasDerivAt_radialVelocity (mem_univ l) (mem_univ l₀)).continuousAt
  have hdr : ∀ l, HasDerivAt (fun l => x l 1) (deriv x l 1) l := fun l =>
    h.hasDerivAt_radius (mem_univ l)
  -- the radius decreases
  have hneg : ∀ l, deriv x l 1 < 0 := by
    intro l
    by_contra hc
    have hpos : 0 < deriv x l 1 := lt_of_le_of_ne (not_lt.1 hc) (hne l).symm
    have hall : ∀ a, 0 < deriv x a 1 := fun a => by
      by_contra ha
      obtain ⟨m, -, h0⟩ := intermediate_value_uIcc (a := a) (b := l)
        (f := fun l => deriv x l 1) hcont.continuousOn
        (show (0 : ℝ) ∈ uIcc (deriv x a 1) (deriv x l 1) from
          Icc_subset_uIcc ⟨not_lt.1 ha, hpos.le⟩)
      exact hne m h0
    have hmono : StrictMono fun l => x l 1 := strictMono_of_deriv_pos fun a => by
      rw [(hdr a).deriv]
      exact hall a
    obtain ⟨a, ha1, ha2⟩ := ((hinf.eventually_gt_atTop (x l 1)).and
      (eventually_le_atBot l)).exists
    exact absurd (hmono.monotone ha2) (not_le.2 ha1)
  have hanti : Antitone fun l => x l 1 := (strictAnti_of_deriv_neg fun a => by
    rw [(hdr a).deriv]
    exact hneg a).antitone
  have hbdd : BddBelow (range fun l => x l 1) :=
    ⟨3 * rs / 2, forall_mem_range.2 fun l => (hgt l).le⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  set ℓ := ⨅ l, x l 1 with hℓ
  have hℓle : 3 * rs / 2 ≤ ℓ := le_ciInf fun l => (hgt l).le
  rcases eq_or_lt_of_le hℓle with heq | hlt
  · rwa [← heq] at hlim
  exfalso
  have hℓ0 : 0 < ℓ := lt_trans (by positivity) hlt
  have hc : 0 < |energy rs x l₀| * √(lightRadialSq rs (criticalImpact rs) ℓ) :=
    mul_pos (abs_pos.2 hE) (sqrt_pos.2 (lightRadialSq_critical_pos hrs0 hlt))
  set c := |energy rs x l₀| * √(lightRadialSq rs (criticalImpact rs) ℓ) with hcdef
  have hslope : ∀ l, deriv x l 1 ≤ -c := fun l => by
    have hℓl : ℓ ≤ x l 1 := ciInf_le hbdd l
    have hmono : lightRadialSq rs (criticalImpact rs) ℓ
        ≤ lightRadialSq rs (criticalImpact rs) (x l 1) := by
      rcases eq_or_lt_of_le hℓl with he | hl
      · rw [he]
      · have h1 := lapse_div_sq_lt hℓ0 hlt.le hl
        have h2 := mul_le_mul_of_nonneg_left h1.le (sq_nonneg (criticalImpact rs))
        unfold lightRadialSq
        linarith
    have h1 : c ≤ |deriv x l 1| := by
      refine (sq_le_sq₀ hc.le (abs_nonneg _)).1 ?_
      rw [hcdef, mul_pow, sq_abs, sq_abs,
        sq_sqrt (lightRadialSq_critical_pos hrs0 hlt).le,
        h.radial_impact (mem_univ l) (mem_univ l₀) hb]
      exact mul_le_mul_of_nonneg_left hmono (sq_nonneg _)
    rw [abs_of_neg (hneg l)] at h1
    linarith
  set T := (x 0 1 - 3 * rs / 2) / c + 1 with hT
  have hT0 : 0 < T := by
    have := div_pos (sub_pos.2 (hgt 0)) hc
    rw [hT]
    linarith
  have h1 := convex_univ.image_sub_le_mul_sub_of_deriv_le
    (f := fun l => x l 1) (C := -c) (continuous_iff_continuousAt.2 fun l =>
      (hdr l).continuousAt).continuousOn
    (fun a _ => (hdr a).differentiableAt.differentiableWithinAt)
    (fun a _ => by rw [(hdr a).deriv]; exact hslope a) 0 (mem_univ _) T (mem_univ _) hT0.le
  have e : -c * (T - 0) = -(x 0 1 - 3 * rs / 2) - c := by
    rw [hT]
    have := hc.ne'
    field_simp
    ring
  rw [e] at h1
  linarith [hgt T]

omit h in
/-- **Above the critical impact parameter the ray returns to infinity**: a ray with `b > b_c`,
defined for all parameter values, that is once outside the photon sphere, has a closest approach
`r₀ > 3 r_s/2` with `b = r₀/√(1 - r_s/r₀)`, and `r → ∞` in both directions. -/
theorem returns (h : IsEquatorialGeodesic rs hrs 0 x univ) (hrs0 : 0 < rs)
    (hE : energy rs x l₁ ≠ 0) (hb : |angularMomentum x l₁| = b * |energy rs x l₁|)
    (hbc : criticalImpact rs < b) (hr : 3 * rs / 2 < x l₁ 1) :
    Tendsto (fun l => x l 1) atBot atTop ∧ Tendsto (fun l => x l 1) atTop atTop
      ∧ ∃ l₀, 3 * rs / 2 < x l₀ 1 ∧ impactParameter rs (x l₀ 1) = b
        ∧ ∀ l, x l₀ 1 ≤ x l 1 := by
  obtain ⟨r₀, h₀, hr₀b⟩ := exists_closestApproach hrs0 hbc
  obtain ⟨hr₀, -, -⟩ := closestApproach_bounds hrs h₀
  obtain ⟨y, τ, hy⟩ := exists_isLightRay hrs h₀
  obtain ⟨c, t₀, σ, φ₀, -, heq⟩ :=
    h.exists_eqOn_lightRay hy h₀ (mem_univ l₁) hr hE (hr₀b ▸ hb)
  set E := energy rs x l₁ with hEdef
  have hr1 : (fun l => x l 1) = fun l => y (E * l + c) 1 := funext fun l => by
    rw [heq (mem_univ l)]
    simp [copyCurve]
  have hxl : ∀ l, x l 1 = y (E * l + c) 1 := fun l => congrFun hr1 l
  have h0 : x (-c / E) 1 = r₀ := by
    rw [hxl, mul_div_cancel₀ _ hE, neg_add_cancel, hy.radius_zero]
  have hboth : Tendsto (fun l => x l 1) atBot atTop ∧ Tendsto (fun l => x l 1) atTop atTop := by
    rw [hr1]
    rcases lt_or_gt_of_ne hE with hEneg | hEpos
    · refine ⟨(hy.tendsto_radius_atTop hr₀).comp ?_, (hy.tendsto_radius_atBot hr₀).comp ?_⟩
      · exact tendsto_atTop_add_const_right _ c (tendsto_id.const_mul_atBot_of_neg hEneg)
      · exact tendsto_atBot_add_const_right _ c (tendsto_id.const_mul_atTop_of_neg hEneg)
    · refine ⟨(hy.tendsto_radius_atBot hr₀).comp ?_, (hy.tendsto_radius_atTop hr₀).comp ?_⟩
      · exact tendsto_atBot_add_const_right _ c (tendsto_id.const_mul_atBot hEpos)
      · exact tendsto_atTop_add_const_right _ c (tendsto_id.const_mul_atTop hEpos)
  refine ⟨hboth.1, hboth.2, -c / E, by rw [h0]; exact h₀, by rw [h0, hr₀b], fun l => ?_⟩
  rw [h0, hxl]
  exact hy.le_radius hr₀ _

end IsEquatorialGeodesic

/-! ### The cross section for capture -/

/-- The impact vectors `β` in the plane whose rays are **captured**: there is a light ray with
`|L/E| = ‖β‖` that comes from infinity and comes arbitrarily close to the horizon. -/
def captureImpacts (rs : ℝ) (hrs : 0 ≤ rs) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {β | ∃ x : ℝ → Fin 4 → ℝ, ∃ S : Set ℝ, IsEquatorialGeodesic rs hrs 0 x S
    ∧ (∃ l₀ ∈ S, energy rs x l₀ ≠ 0 ∧ |angularMomentum x l₀| = ‖β‖ * |energy rs x l₀|)
    ∧ (∀ Λ, ∃ l ∈ S, l < Λ) ∧ Tendsto (fun l => x l 1) atBot atTop
    ∧ ∀ R, rs < R → ∃ l ∈ S, x l 1 < R}

/-- The **cross section for capture**: the area of the impact vectors of the captured rays. -/
noncomputable def captureCrossSection (rs : ℝ) (hrs : 0 ≤ rs) : ℝ≥0∞ :=
  volume (captureImpacts rs hrs)

/-- **Exactly the rays with `b < b_c` are captured.** -/
theorem captureImpacts_eq (hrs : 0 < rs) :
    captureImpacts rs hrs.le = ball 0 (criticalImpact rs) := by
  ext β
  rw [mem_ball_zero_iff]
  constructor
  · rintro ⟨x, S, h, ⟨l₀, h₀, hE, hb⟩, hunb, hinf, hdown⟩
    by_contra hc
    -- a point of the ray far outside, inside its domain
    obtain ⟨M, hM⟩ := eventually_atBot.1 (hinf.eventually_gt_atTop (3 * rs / 2))
    obtain ⟨l₁, h₁, hlt⟩ := hunb M
    have hr : 3 * rs / 2 < x l₁ 1 := hM l₁ hlt.le
    have hout : ∀ l ∈ S, 3 * rs / 2 ≤ x l 1 := by
      intro l hl
      rcases eq_or_lt_of_le (not_lt.1 hc) with heq | hgt
      · rw [← heq] at hb
        exact (h.photonSphere_lt_radius hrs h₀ hb h₁ hr l hl).le
      · obtain ⟨r₀, h3, hr₀b⟩ := exists_closestApproach hrs hgt
        obtain ⟨hr₀, -, -⟩ := closestApproach_bounds hrs.le h3
        obtain ⟨y, τ, hy⟩ := exists_isLightRay hrs.le h3
        have hE1 : energy rs x l₁ = energy rs x l₀ := h.energy_const h₁ h₀
        have hL1 : angularMomentum x l₁ = angularMomentum x l₀ :=
          h.angularMomentum_const h₁ h₀
        obtain ⟨c, t₀, σ, φ₀, -, heq⟩ := h.exists_eqOn_lightRay hy h3 h₁ hr (hE1 ▸ hE)
          (by rw [hE1, hL1, hr₀b]; exact hb)
        have e : x l 1 = y (energy rs x l₁ * l + c) 1 := by
          rw [heq hl]
          simp [copyCurve]
        exact h3.le.trans (e ▸ hy.le_radius hr₀ _)
    obtain ⟨l, hl, hlt'⟩ := hdown (3 * rs / 2) (by linarith)
    exact absurd (hout l hl) (not_le.2 hlt')
  · intro hβ
    have hpos : ∀ r, rs < r → 0 < lightRadialSq rs ‖β‖ r := fun r hr =>
      lightRadialSq_pos_of_lt hrs.le (norm_nonneg β) hβ hr
    obtain ⟨x, S, h, hx, hunb, htop, hmem⟩ :=
      exists_infallingRay (R₀ := 2 * rs) hrs.le le_rfl hpos (by linarith)
    obtain ⟨l₀, h₀, -⟩ := hunb 0
    obtain ⟨-, -, hE, hL⟩ := hx l₀ h₀
    refine ⟨x, S, h, ⟨l₀, h₀, by rw [hE]; exact one_ne_zero, ?_⟩, hunb, htop, fun R hR => ?_⟩
    · rw [hE, hL, abs_one, mul_one, abs_norm]
    · obtain ⟨R', h1, h2⟩ := exists_between hR
      obtain ⟨hS, hxR⟩ := hmem R' h1
      exact ⟨_, hS, hxR.trans_lt h2⟩

/-- **The cross section for capture is `π b_c² = 27 π r_s²/4`.** -/
theorem captureCrossSection_eq (hrs : 0 < rs) :
    captureCrossSection rs hrs.le = ENNReal.ofReal (27 * π * rs ^ 2 / 4) := by
  rw [captureCrossSection, captureImpacts_eq hrs, EuclideanSpace.volume_ball_fin_two,
    ← ENNReal.ofReal_pow (criticalImpact_nonneg hrs.le),
    ← ENNReal.ofReal_mul (sq_nonneg _), sq_criticalImpact]
  congr 1
  ring

end PhysicsMath.Relativity.ClassicalTests
