module

public import PhysicsMath.Relativity.BlackHoles.Redshift
public import PhysicsMath.Relativity.ClassicalTests.Capture

/-!
# The shadow of a black hole

A static observer at the radius `R` sees a light ray at the angle `α` from the direction to the
centre, where `α` is computed from the components of the wave vector in the observer's orthonormal
frame. Then `sin α = (b/R) √(1 - r_s/R)` (Synge). A ray that arrives from the side of the black hole
(`cos α > 0`) at `R > 3 r_s/2`, followed backwards, comes from infinity exactly if
`sin α > (3√3/2) (r_s/R) √(1 - r_s/R)`. The other directions are dark: the shadow. At
`R = 3 r_s/2` it contains the whole half of the sky on the side of the black hole.

## Physical assumptions
- Light moves on null geodesics (`General/Postulates.lean`); an observer measures the components of
  the wave vector in its rest frame.

## Main definitions
- `radialDirection`, `azimuthalDirection`: the spatial directions of the static frame
- `observedAngle`

## Main results
- `IsEquatorialGeodesic.sin_observedAngle`, `IsEquatorialGeodesic.cos_observedAngle_pos_iff`
- `IsEquatorialGeodesic.comes_from_infinity_iff`
- `IsEquatorialGeodesic.not_from_infinity_photonSphere`

## References
- J. L. Synge, *The Escape of Photons from Gravitationally Intense Stars*, Mon. Not. R. Astron.
  Soc. 131, 463 (1966)
-/

@[expose] public section

open Real Set Filter
open scoped Matrix Topology
open PhysicsMath.Relativity.General PhysicsMath.Relativity.BlackHoles

namespace PhysicsMath.Relativity.ClassicalTests

variable {rs l₁ : ℝ} {hrs : 0 ≤ rs} {x : ℝ → Fin 4 → ℝ} {s : Set ℝ}

/-- The unit vector `e_r = √(1 - r_s/r) ∂_r` of the static frame. -/
noncomputable def radialDirection (rs : ℝ) (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  Pi.single 1 √(1 - rs / y 1)

/-- The unit vector `e_φ = (1/r) ∂_φ` of the static frame in the equatorial plane. -/
noncomputable def azimuthalDirection (y : Fin 4 → ℝ) : Fin 4 → ℝ := Pi.single 3 (y 1)⁻¹

/-- The **angle** `α` at which a static observer sees light of the wave vector `k`, measured from
the direction to the centre: `cos α = k^r̂ / √(k^r̂² + k^φ̂²)` with the frame components
`k^r̂ = -g(e_r, k)`, `k^φ̂ = -g(e_φ, k)`. The light arrives in the direction `k`, so it is seen in
the direction `-k`. -/
noncomputable def observedAngle (rs : ℝ) (hrs : 0 ≤ rs) (y k : Fin 4 → ℝ) : ℝ :=
  arccos (-measuredFrequency (schwarzschildMetric rs hrs) y (radialDirection rs y) k
    / √(measuredFrequency (schwarzschildMetric rs hrs) y (radialDirection rs y) k ^ 2
      + measuredFrequency (schwarzschildMetric rs hrs) y (azimuthalDirection y) k ^ 2))

private theorem measuredFrequency_single (y k : Fin 4 → ℝ) (a : Fin 4) (c : ℝ) :
    measuredFrequency (schwarzschildMetric rs hrs) y (Pi.single a c) k
      = c * (schwarzschildDiagonal rs a y * k a) := by
  have hg : (schwarzschildMetric rs hrs).toFun y
      = Matrix.diagonal fun a => schwarzschildDiagonal rs a y := rfl
  rw [measuredFrequency, hg, single_dotProduct, Matrix.mulVec_diagonal]

namespace IsEquatorialGeodesic

/-- The frame components `k^r̂ = r'/√(1 - r_s/r)` and `k^φ̂ = r φ'`, and
`k^r̂² + k^φ̂² = E²/(1 - r_s/r)`. -/
private theorem frame_components (h : IsEquatorialGeodesic rs hrs 0 x s) (h₁ : l₁ ∈ s) :
    -measuredFrequency (schwarzschildMetric rs hrs) (x l₁) (radialDirection rs (x l₁))
        (deriv x l₁) = deriv x l₁ 1 / √(1 - rs / x l₁ 1)
    ∧ measuredFrequency (schwarzschildMetric rs hrs) (x l₁) (azimuthalDirection (x l₁))
        (deriv x l₁) = -(angularMomentum x l₁ / x l₁ 1)
    ∧ (deriv x l₁ 1 / √(1 - rs / x l₁ 1)) ^ 2 + (angularMomentum x l₁ / x l₁ 1) ^ 2
      = energy rs x l₁ ^ 2 / (1 - rs / x l₁ 1) := by
  have hf := h.lapse_pos h₁
  have hr := h.radius_pos h₁
  have hsf := (sqrt_pos.2 hf).ne'
  have hs2 := sq_sqrt hf.le
  refine ⟨?_, ?_, ?_⟩
  · rw [radialDirection, measuredFrequency_single]
    have e : schwarzschildDiagonal rs 1 (x l₁) = -(1 - rs / x l₁ 1)⁻¹ := by
      simp [schwarzschildDiagonal]
    rw [e]
    set f := 1 - rs / x l₁ 1
    set q := √f with hq
    rw [← hs2]
    field_simp
  · rw [azimuthalDirection, measuredFrequency_single]
    have e : schwarzschildDiagonal rs 3 (x l₁) = -x l₁ 1 ^ 2 := by
      simp [schwarzschildDiagonal, h.polar l₁ h₁]
    have e3 : deriv x l₁ 3 = angularMomentum x l₁ / x l₁ 1 ^ 2 := by
      rw [h.angularMomentum_apply h₁, mul_div_cancel_left₀ _ (pow_ne_zero 2 hr.ne')]
    rw [e, e3]
    have := hr.ne'
    field_simp
  · rw [div_pow, hs2, h.radial_light h₁ h₁]
    have h1 := hr.ne'
    have h2 := hf.ne'
    set f := 1 - rs / x l₁ 1
    field_simp
    ring

/-- **The angle of Synge**: `sin α = (b/R) √(1 - r_s/R)` with `b = |L/E|`. -/
theorem sin_observedAngle (h : IsEquatorialGeodesic rs hrs 0 x s) (h₁ : l₁ ∈ s)
    (hE : energy rs x l₁ ≠ 0) :
    sin (observedAngle rs hrs (x l₁) (deriv x l₁))
      = |angularMomentum x l₁| / |energy rs x l₁| / x l₁ 1 * √(1 - rs / x l₁ 1) := by
  obtain ⟨h1, h2, h3⟩ := h.frame_components h₁
  have hf := h.lapse_pos h₁
  have hr := h.radius_pos h₁
  have hsf := sqrt_pos.2 hf
  have hsq : measuredFrequency (schwarzschildMetric rs hrs) (x l₁) (radialDirection rs (x l₁))
      (deriv x l₁) ^ 2 = (deriv x l₁ 1 / √(1 - rs / x l₁ 1)) ^ 2 := by
    rw [← h1, neg_sq]
  rw [observedAngle, h1, hsq, h2, neg_sq, h3, sin_arccos]
  set p := deriv x l₁ 1 / √(1 - rs / x l₁ 1) with hp
  set q := angularMomentum x l₁ / x l₁ 1 with hq
  set n := energy rs x l₁ ^ 2 / (1 - rs / x l₁ 1) with hn
  have hn0 : 0 < n := div_pos (by positivity) hf
  have e : 1 - (p / √n) ^ 2 = q ^ 2 / n := by
    rw [div_pow, sq_sqrt hn0.le, eq_div_iff hn0.ne', sub_mul, one_mul,
      div_mul_cancel₀ _ hn0.ne', ← h3]
    ring
  rw [e, sqrt_div (sq_nonneg _), sqrt_sq_eq_abs, hn, sqrt_div (sq_nonneg _), sqrt_sq_eq_abs,
    hq, abs_div, abs_of_pos hr]
  have := (abs_pos.2 hE).ne'
  have := hsf.ne'
  have := hr.ne'
  field_simp

/-- `cos α > 0` means that the light moves outwards when it arrives: it comes from the side of the
black hole. -/
theorem cos_observedAngle_pos_iff (h : IsEquatorialGeodesic rs hrs 0 x s) (h₁ : l₁ ∈ s)
    (hE : energy rs x l₁ ≠ 0) :
    0 < cos (observedAngle rs hrs (x l₁) (deriv x l₁)) ↔ 0 < deriv x l₁ 1 := by
  obtain ⟨h1, h2, h3⟩ := h.frame_components h₁
  have hf := h.lapse_pos h₁
  have hsf := sqrt_pos.2 hf
  have hsq : measuredFrequency (schwarzschildMetric rs hrs) (x l₁) (radialDirection rs (x l₁))
      (deriv x l₁) ^ 2 = (deriv x l₁ 1 / √(1 - rs / x l₁ 1)) ^ 2 := by
    rw [← h1, neg_sq]
  have hn0 : 0 < energy rs x l₁ ^ 2 / (1 - rs / x l₁ 1) := div_pos (by positivity) hf
  have habs : |deriv x l₁ 1 / √(1 - rs / x l₁ 1)|
      ≤ √(energy rs x l₁ ^ 2 / (1 - rs / x l₁ 1)) := by
    refine abs_le_sqrt ?_
    rw [← h3]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hb := abs_le.1 (show |deriv x l₁ 1 / √(1 - rs / x l₁ 1)
      / √(energy rs x l₁ ^ 2 / (1 - rs / x l₁ 1))| ≤ 1 by
    rw [abs_div, abs_of_pos (sqrt_pos.2 hn0), div_le_one (sqrt_pos.2 hn0)]
    exact habs)
  rw [observedAngle, h1, hsq, h2, neg_sq, h3, cos_arccos hb.1 hb.2,
    div_pos_iff_of_pos_right (sqrt_pos.2 hn0), div_pos_iff_of_pos_right hsf]

/-- **The shadow** (Synge): let a light ray with `E > 0` arrive at `R = r(λ₁) > 3 r_s/2` moving
outwards. Followed backwards it comes from infinity (there is a complete light ray that agrees with
it, with `r → ∞` for `λ → -∞`) exactly if `sin α > (3√3/2) (r_s/R) √(1 - r_s/R)`. -/
theorem comes_from_infinity_iff (h : IsEquatorialGeodesic rs hrs 0 x s) (hrs0 : 0 < rs)
    (h₁ : l₁ ∈ s) (hE : 0 < energy rs x l₁) (hR : 3 * rs / 2 < x l₁ 1)
    (hout : 0 < deriv x l₁ 1) :
    (∃ y : ℝ → Fin 4 → ℝ, IsEquatorialGeodesic rs hrs 0 y univ ∧ EqOn y x s
        ∧ Tendsto (fun l => y l 1) atBot atTop)
      ↔ 3 * √3 / 2 * (rs / x l₁ 1) * √(1 - rs / x l₁ 1)
          < sin (observedAngle rs hrs (x l₁) (deriv x l₁)) := by
  have hE0 := hE.ne'
  have hr := h.radius_pos h₁
  have hsf := sqrt_pos.2 (h.lapse_pos h₁)
  set b := |angularMomentum x l₁| / |energy rs x l₁| with hbdef
  have hb : |angularMomentum x l₁| = b * |energy rs x l₁| := by
    rw [hbdef, div_mul_cancel₀ _ (abs_pos.2 hE0).ne']
  have hb0 : 0 ≤ b := div_nonneg (abs_nonneg _) (abs_nonneg _)
  have hiff : 3 * √3 / 2 * (rs / x l₁ 1) * √(1 - rs / x l₁ 1)
        < sin (observedAngle rs hrs (x l₁) (deriv x l₁)) ↔ criticalImpact rs < b := by
    rw [h.sin_observedAngle h₁ hE0, ← hbdef]
    have e : 3 * √3 / 2 * (rs / x l₁ 1) = criticalImpact rs / x l₁ 1 := by
      rw [criticalImpact]
      ring
    rw [e, mul_lt_mul_iff_left₀ hsf, div_lt_div_iff_of_pos_right hr]
  rw [hiff]
  constructor
  · rintro ⟨y, hy, heq, hinf⟩
    by_contra hc
    have hev : y =ᶠ[𝓝 l₁] x := heq.eventuallyEq_of_mem (h.isOpen.mem_nhds h₁)
    have hyx : y l₁ = x l₁ := heq h₁
    have hd : deriv y l₁ = deriv x l₁ := hev.deriv_eq
    have hyE : energy rs y l₁ = energy rs x l₁ := by
      simp only [BlackHoles.energy, hyx, hd]
    have hyL : angularMomentum y l₁ = angularMomentum x l₁ := by
      simp only [angularMomentum, hyx, hd]
    have hyb : |angularMomentum y l₁| = b * |energy rs y l₁| := by rw [hyE, hyL, hb]
    have hyE0 : energy rs y l₁ ≠ 0 := hyE ▸ hE0
    have hyR : 3 * rs / 2 < y l₁ 1 := hyx ▸ hR
    have hyout : 0 < deriv y l₁ 1 := hd ▸ hout
    -- `r'` has no zero
    have hne : ∀ l, deriv y l 1 ≠ 0 := by
      intro l h0
      have h2 := hy.radial_impact (mem_univ l) (mem_univ l₁) hyb
      rw [h0, zero_pow two_ne_zero, eq_comm, mul_eq_zero] at h2
      have h3 := h2.resolve_left (pow_ne_zero 2 hyE0)
      rcases eq_or_lt_of_le (not_lt.1 hc) with heqb | hlt
      · have hbc : |angularMomentum y l₁| = criticalImpact rs * |energy rs y l₁| := heqb ▸ hyb
        have h4 := hy.photonSphere_lt_radius hrs0 (mem_univ l₁) hbc (mem_univ l₁) hyR l
          (mem_univ l)
        exact (lightRadialSq_critical_pos hrs0 h4).ne' (heqb ▸ h3)
      · exact (lightRadialSq_pos_of_lt hrs hb0 hlt (hy.lt_radius (mem_univ l))).ne' h3
    have hcont : Continuous fun l => deriv y l 1 := continuous_iff_continuousAt.2 fun l =>
      (hy.hasDerivAt_radialVelocity (mem_univ l) (mem_univ l₁)).continuousAt
    have hpos : ∀ a, 0 < deriv y a 1 := fun a => by
      by_contra ha
      obtain ⟨m, -, h0⟩ := intermediate_value_uIcc (a := a) (b := l₁)
        (f := fun l => deriv y l 1) hcont.continuousOn
        (show (0 : ℝ) ∈ uIcc (deriv y a 1) (deriv y l₁ 1) from
          Icc_subset_uIcc ⟨not_lt.1 ha, hyout.le⟩)
      exact hne m h0
    have hmono : StrictMono fun l => y l 1 := strictMono_of_deriv_pos fun a => by
      rw [(hy.hasDerivAt_radius (mem_univ a)).deriv]
      exact hpos a
    obtain ⟨a, ha1, ha2⟩ := ((hinf.eventually_gt_atTop (y l₁ 1)).and
      (eventually_le_atBot l₁)).exists
    exact absurd (hmono.monotone ha2) (not_le.2 ha1)
  · intro hbc
    obtain ⟨r₀, h₀, hr₀b⟩ := exists_closestApproach hrs0 hbc
    obtain ⟨hr₀, -, -⟩ := closestApproach_bounds hrs h₀
    obtain ⟨z, τ, hz⟩ := exists_isLightRay hrs h₀
    obtain ⟨c, t₀, σ, φ₀, hσ, heq⟩ :=
      h.exists_eqOn_lightRay hz h₀ h₁ hR hE0 (hr₀b ▸ hb)
    set E := energy rs x l₁ with hEdef
    have hcopy := hz.geodesic.copy (t₀ := t₀) (φ₀ := φ₀) (k := E) (c := c) (t := univ) hσ
      isOpen_univ isPreconnected_univ (fun _ _ => mem_univ _)
      (fun l _ => hz.energy l) (fun l _ => hz.angularMomentum l)
    rw [mul_zero] at hcopy
    refine ⟨_, hcopy, heq.symm, ?_⟩
    have e : (fun l => copyCurve z E c t₀ σ φ₀ l 1) = fun l => z (E * l + c) 1 :=
      funext fun l => by simp [copyCurve]
    rw [e]
    exact (hz.tendsto_radius_atBot hr₀).comp
      (tendsto_atBot_add_const_right _ c (tendsto_id.const_mul_atBot hE))

/-- **On the photon sphere the half of the sky on the side of the black hole is dark**: no light
that arrives at `R = 3 r_s/2` from there comes from infinity. -/
theorem not_from_infinity_photonSphere (h : IsEquatorialGeodesic rs hrs 0 x s) (hrs0 : 0 < rs)
    (h₁ : l₁ ∈ s) (hE : energy rs x l₁ ≠ 0) (hR : x l₁ 1 = 3 * rs / 2)
    (hout : 0 < deriv x l₁ 1) :
    ¬∃ y : ℝ → Fin 4 → ℝ, IsEquatorialGeodesic rs hrs 0 y univ ∧ EqOn y x s
        ∧ Tendsto (fun l => y l 1) atBot atTop := by
  rintro ⟨y, hy, heq, hinf⟩
  have hev : y =ᶠ[𝓝 l₁] x := heq.eventuallyEq_of_mem (h.isOpen.mem_nhds h₁)
  have hyx : y l₁ = x l₁ := heq h₁
  have hd : deriv y l₁ = deriv x l₁ := hev.deriv_eq
  have hyE : energy rs y l₁ ≠ 0 := by
    have e : energy rs y l₁ = energy rs x l₁ := by simp only [BlackHoles.energy, hyx, hd]
    exact e ▸ hE
  set b := |angularMomentum y l₁| / |energy rs y l₁| with hbdef
  have hyb : |angularMomentum y l₁| = b * |energy rs y l₁| := by
    rw [hbdef, div_mul_cancel₀ _ (abs_pos.2 hyE).ne']
  have hb0 : 0 ≤ b := div_nonneg (abs_nonneg _) (abs_nonneg _)
  have hbc : b < criticalImpact rs := by
    have h1 := hy.radial_impact (mem_univ l₁) (mem_univ l₁) hyb
    have h2 : 0 < lightRadialSq rs b (y l₁ 1) := by
      refine pos_of_mul_pos_right (h1 ▸ ?_) (sq_nonneg (energy rs y l₁))
      rw [hd]
      positivity
    have e : lightRadialSq rs b (y l₁ 1) = 1 - b ^ 2 / criticalImpact rs ^ 2 := by
      rw [hyx, hR, lightRadialSq, sq_criticalImpact]
      have := hrs0.ne'
      field_simp
      ring
    have hc0 : 0 < criticalImpact rs := mul_pos (by positivity) hrs0
    rw [e, sub_pos, div_lt_one (pow_pos hc0 2)] at h2
    exact (sq_lt_sq₀ hb0 hc0.le).1 h2
  have hne : ∀ l, deriv y l 1 ≠ 0 := by
    intro l h0
    have h2 := hy.radial_impact (mem_univ l) (mem_univ l₁) hyb
    rw [h0, zero_pow two_ne_zero, eq_comm, mul_eq_zero] at h2
    exact (lightRadialSq_pos_of_lt hrs hb0 hbc (hy.lt_radius (mem_univ l))).ne'
      (h2.resolve_left (pow_ne_zero 2 hyE))
  have hcont : Continuous fun l => deriv y l 1 := continuous_iff_continuousAt.2 fun l =>
    (hy.hasDerivAt_radialVelocity (mem_univ l) (mem_univ l₁)).continuousAt
  have hpos : ∀ a, 0 < deriv y a 1 := fun a => by
    by_contra ha
    obtain ⟨m, -, h0⟩ := intermediate_value_uIcc (a := a) (b := l₁)
      (f := fun l => deriv y l 1) hcont.continuousOn
      (show (0 : ℝ) ∈ uIcc (deriv y a 1) (deriv y l₁ 1) from
        Icc_subset_uIcc ⟨not_lt.1 ha, (hd ▸ hout).le⟩)
    exact hne m h0
  have hmono : StrictMono fun l => y l 1 := strictMono_of_deriv_pos fun a => by
    rw [(hy.hasDerivAt_radius (mem_univ a)).deriv]
    exact hpos a
  obtain ⟨a, ha1, ha2⟩ := ((hinf.eventually_gt_atTop (y l₁ 1)).and
    (eventually_le_atBot l₁)).exists
  exact absurd (hmono.monotone ha2) (not_le.2 ha1)

end IsEquatorialGeodesic

end PhysicsMath.Relativity.ClassicalTests
