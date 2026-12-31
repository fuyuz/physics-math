module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.LogMinusRatio

/-!
# Rotation curves of galaxies

A body on a circle of radius `r` around the centre of a spherical distribution of mass has the
speed `v² = G M(r)/r`, where `M(r)` is the mass inside. A speed that does not depend on `r`, as
measured in the outer parts of galaxies (Rubin and Ford), needs `M(r) = v² r/G`, that is the
density `v²/(4πG r²)`; outside all the mass `v ∝ r^(-1/2)`. The profile
`ρ_s/(x (1 + x)²)`, `x = r/r_s`, of Navarro, Frenk and White has the mass
`4π ρ_s r_s³ (ln (1 + x) - x/(1 + x))`, which grows without bound, and a rotation curve with a
single maximum, at `x` between `2.1` and `2.2`.

The matter that such curves require in addition to the visible one has not been observed directly.

## Physical assumptions
Newton's law of gravitation for a spherically symmetric distribution of mass: the acceleration at
the distance `r` is `G M(r)/r²` towards the centre (the shell theorem; the analogous statement of
electrostatics is in `Electromagnetism/Electrostatics/Spherical.lean`). The density profile of Navarro, Frenk and White is a **fit
to numerical simulations**, taken as an input.

## Main definitions
- `massWithin ρ r`, `IsOrbit G M x`, `circularSpeedSq G M r`, `nfwDensity ρs rs`

## Main results
- `isOrbit_circle_iff`: `v² = G M(r)/r`
- `flat_iff_mass`, `flat_iff_density`
- `circularSpeedSq_outside`
- `massWithin_nfw`, `tendsto_massWithin_nfw`
- `nfw_rotationCurve`

## References
- V. C. Rubin, W. K. Ford, *Rotation of the Andromeda Nebula from a Spectroscopic Survey of
  Emission Regions*, Astrophys. J. **159**, 379 (1970), doi 10.1086/150317
- J. F. Navarro, C. S. Frenk, S. D. M. White, *The Structure of Cold Dark Matter Halos*,
  Astrophys. J. **462**, 563 (1996), doi 10.1086/177173
-/

@[expose] public section

open Real Set Filter MeasureTheory intervalIntegral PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.Astrophysics.DarkMatter

variable {G v r R ρs rs ω : ℝ} {ρ M : ℝ → ℝ}

/-- The mass inside the radius `r` of the spherical density `ρ`. -/
noncomputable def massWithin (ρ : ℝ → ℝ) (r : ℝ) : ℝ := ∫ t in (0 : ℝ)..r, 4 * π * t ^ 2 * ρ t

/-- A motion in a plane through the centre, written in `ℂ`, that obeys Newton's equation in the
field of the spherical mass `M(r)`: `x'' = -(G M(|x|)/|x|³) x`. -/
structure IsOrbit (G : ℝ) (M : ℝ → ℝ) (x : ℝ → ℂ) : Prop where
  /-- The motion has a velocity. -/
  differentiable : Differentiable ℝ x
  /-- Newton's equation. -/
  newton : ∀ t, HasDerivAt (deriv x) (-(G * M ‖x t‖ / ‖x t‖ ^ 3) • x t) t

/-- The square of the speed on a circular orbit, `G M(r)/r`. -/
noncomputable def circularSpeedSq (G : ℝ) (M : ℝ → ℝ) (r : ℝ) : ℝ := G * M r / r

/-- The circle of radius `r` with the angular frequency `ω`. -/
noncomputable def circle (r ω : ℝ) (t : ℝ) : ℂ := r * Complex.exp ((ω * t : ℝ) * Complex.I)

private theorem hasDerivAt_circle (r ω t : ℝ) :
    HasDerivAt (circle r ω) (ω * Complex.I * circle r ω t) t := by
  have h := ((((hasDerivAt_id' t).const_mul ω).ofReal_comp.mul_const Complex.I).cexp).const_mul
    (r : ℂ)
  refine h.congr_deriv ?_
  rw [circle]
  push_cast
  ring

/-- **A circular motion obeys Newton's equation exactly if its speed is `v² = G M(r)/r`.** -/
theorem isOrbit_circle_iff (hr : 0 < r) (G : ℝ) (M : ℝ → ℝ) (ω : ℝ) :
    IsOrbit G M (circle r ω)
      ↔ ∀ t, ‖deriv (circle r ω) t‖ ^ 2 = circularSpeedSq G M r := by
  have hnorm : ∀ t, ‖circle r ω t‖ = r := fun t => by
    rw [circle, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, mul_one,
      Real.norm_of_nonneg hr.le]
  have hd : deriv (circle r ω) = fun t => ω * Complex.I * circle r ω t :=
    funext fun t => (hasDerivAt_circle r ω t).deriv
  have hv : ∀ t, ‖deriv (circle r ω) t‖ ^ 2 = (ω * r) ^ 2 := fun t => by
    rw [hd, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, mul_one, hnorm, mul_pow,
      mul_pow, Real.norm_eq_abs, sq_abs]
  have hacc : ∀ t, HasDerivAt (deriv (circle r ω)) (-(ω ^ 2) • circle r ω t) t := fun t => by
    rw [hd]
    refine ((hasDerivAt_circle r ω t).const_mul (ω * Complex.I)).congr_deriv ?_
    rw [Complex.real_smul]
    push_cast
    linear_combination (ω : ℂ) ^ 2 * circle r ω t * Complex.I_sq
  have key : (ω * r) ^ 2 = circularSpeedSq G M r ↔ ω ^ 2 = G * M r / r ^ 3 := by
    rw [circularSpeedSq, eq_div_iff hr.ne', eq_div_iff (pow_ne_zero 3 hr.ne')]
    ring_nf
  simp only [hv, forall_const, key]
  constructor
  · intro h
    have h1 := (h.newton 0).unique (hacc 0)
    rw [hnorm] at h1
    have h0 : circle r ω 0 ≠ 0 := fun h => hr.ne' (by rw [← hnorm 0, h, norm_zero])
    exact (neg_inj.1 (smul_left_injective ℝ h0 h1)).symm
  · intro h
    refine ⟨fun t => (hasDerivAt_circle r ω t).differentiableAt, fun t => ?_⟩
    rw [hnorm, ← h]
    exact hacc t

/-- There is a circular orbit at every radius where the mass is not negative. -/
theorem exists_isOrbit_circle (hr : 0 < r) (h : 0 ≤ G * M r) :
    ∃ ω, IsOrbit G M (circle r ω)
      ∧ ∀ t, ‖deriv (circle r ω) t‖ = √(circularSpeedSq G M r) := by
  have hv : 0 ≤ circularSpeedSq G M r := div_nonneg h hr.le
  set ω := √(circularSpeedSq G M r) / r with hω
  have hs : ∀ t, ‖deriv (circle r ω) t‖ = √(circularSpeedSq G M r) := fun t => by
    rw [(hasDerivAt_circle r ω t).deriv, norm_mul, norm_mul, Complex.norm_I, mul_one, circle,
      norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Complex.norm_real, mul_one,
      Real.norm_of_nonneg hr.le, Real.norm_of_nonneg (div_nonneg (sqrt_nonneg _) hr.le),
      div_mul_cancel₀ _ hr.ne']
  refine ⟨ω, (isOrbit_circle_iff hr G M ω).2 fun t => ?_, hs⟩
  rw [hs, sq_sqrt hv]

/-! ### Flat curves and the curve outside the mass -/

/-- **A flat rotation curve needs a mass that grows like the radius.** -/
theorem flat_iff_mass (hG : G ≠ 0) (M : ℝ → ℝ) (v : ℝ) :
    (∀ r, 0 < r → circularSpeedSq G M r = v ^ 2) ↔ ∀ r, 0 < r → M r = v ^ 2 * r / G := by
  refine forall₂_congr fun r hr => ?_
  rw [circularSpeedSq, div_eq_iff hr.ne', eq_div_iff hG, mul_comm G]

/-- **A flat rotation curve is that of the density `v²/(4πG r²)`.** -/
theorem flat_iff_density (hG : G ≠ 0) (hc : ContinuousOn ρ (Ioi 0))
    (hi : ∀ r, 0 < r → IntervalIntegrable (fun t => 4 * π * t ^ 2 * ρ t) volume 0 r) :
    (∀ r, 0 < r → circularSpeedSq G (massWithin ρ) r = v ^ 2)
      ↔ ∀ r, 0 < r → ρ r = v ^ 2 / (4 * π * G * r ^ 2) := by
  rw [flat_iff_mass hG]
  have hcont : ContinuousOn (fun t => 4 * π * t ^ 2 * ρ t) (Ioi 0) :=
    (continuousOn_const.mul (continuousOn_pow 2)).mul hc
  constructor
  · intro h r hr
    have h1 : HasDerivAt (massWithin ρ) (4 * π * r ^ 2 * ρ r) r :=
      integral_hasDerivAt_right (hi r hr) (hcont.stronglyMeasurableAtFilter isOpen_Ioi r hr)
        (hcont.continuousAt (Ioi_mem_nhds hr))
    have h2 : HasDerivAt (massWithin ρ) (v ^ 2 * 1 / G) r :=
      (((hasDerivAt_id' r).const_mul (v ^ 2)).div_const G).congr_of_eventuallyEq
        ((eventually_gt_nhds hr).mono h)
    have h3 := h1.unique h2
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero (by positivity) hG) hr2)]
    rw [eq_div_iff hG] at h3
    linear_combination h3
  · intro h r hr
    have hae : ∀ᵐ t ∂volume, t ∈ uIoc 0 r → 4 * π * t ^ 2 * ρ t = v ^ 2 / G := by
      refine Eventually.of_forall fun t ht => ?_
      rw [uIoc_of_le hr.le] at ht
      have := ht.1.ne'
      rw [h t ht.1]
      field_simp
    rw [massWithin, integral_congr_ae hae, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]
    ring

/-- **Outside all the mass** `v² = G M(R)/r`: the speed falls like `r^(-1/2)`. -/
theorem circularSpeedSq_outside (h0 : ∀ t, R < t → ρ t = 0)
    (hi : ∀ r, R ≤ r → IntervalIntegrable (fun t => 4 * π * t ^ 2 * ρ t) volume 0 r)
    (hr : R ≤ r) : circularSpeedSq G (massWithin ρ) r = G * massWithin ρ R / r := by
  have h : ∫ t in R..r, 4 * π * t ^ 2 * ρ t = 0 := by
    refine integral_zero_ae (Eventually.of_forall fun t ht => ?_)
    rw [uIoc_of_le hr] at ht
    rw [h0 t ht.1, mul_zero]
  have h1 := integral_interval_sub_left (hi r hr) (hi R le_rfl)
  rw [h, sub_eq_zero] at h1
  rw [circularSpeedSq, massWithin, massWithin, h1]

/-! ### The profile of Navarro, Frenk and White -/

/-- The density `ρ_s/(x (1 + x)²)`, `x = r/r_s`. -/
noncomputable def nfwDensity (ρs rs r : ℝ) : ℝ := ρs / (r / rs * (1 + r / rs) ^ 2)

/-- **The mass of the profile**: `4π ρ_s r_s³ (ln (1 + x) - x/(1 + x))`. -/
theorem massWithin_nfw (ρs : ℝ) (hrs : 0 < rs) (hr : 0 ≤ r) :
    massWithin (nfwDensity ρs rs) r = 4 * π * ρs * rs ^ 3 * logSubRatio (r / rs) := by
  have hpos : ∀ t ∈ uIcc 0 r, -1 < t / rs := fun t ht => by
    rw [uIcc_of_le hr] at ht
    exact lt_of_lt_of_le (by norm_num) (div_nonneg ht.1 hrs.le)
  have he : EqOn (fun t => 4 * π * t ^ 2 * nfwDensity ρs rs t)
      (fun t => 4 * π * ρs * rs ^ 2 * (t / rs / (1 + t / rs) ^ 2)) (uIcc 0 r) := fun t ht => by
    rcases eq_or_ne t 0 with rfl | h0
    · simp
    have h1 : 1 + t / rs ≠ 0 := by linarith [hpos t ht]
    have h2 : rs + t ≠ 0 := by
      rw [show rs + t = rs * (1 + t / rs) by field_simp]
      exact mul_ne_zero hrs.ne' h1
    have := hrs.ne'
    simp only [nfwDensity]
    field_simp
  have hd : ∀ t ∈ uIcc 0 r, HasDerivAt (fun t => 4 * π * ρs * rs ^ 3 * logSubRatio (t / rs))
      (4 * π * ρs * rs ^ 2 * (t / rs / (1 + t / rs) ^ 2)) t := fun t ht => by
    have h := ((hasDerivAt_logSubRatio (hpos t ht)).comp t
      ((hasDerivAt_id' t).div_const rs)).const_mul (4 * π * ρs * rs ^ 3)
    refine h.congr_deriv ?_
    have := hrs.ne'
    field_simp
  rw [massWithin, integral_congr he, integral_eq_sub_of_hasDerivAt hd]
  · rw [zero_div, logSubRatio_zero, mul_zero, sub_zero]
  · refine ContinuousOn.intervalIntegrable (continuousOn_const.mul ?_)
    refine (continuousOn_id.div_const rs).div
      ((continuousOn_const.add (continuousOn_id.div_const rs)).pow 2) fun t ht => ?_
    exact pow_ne_zero 2 (by linarith [hpos t ht] : (0 : ℝ) < 1 + t / rs).ne'

/-- The mass of the profile grows without bound. -/
theorem tendsto_massWithin_nfw (hρ : 0 < ρs) (hrs : 0 < rs) :
    Tendsto (massWithin (nfwDensity ρs rs)) atTop atTop := by
  have h : Tendsto (fun r => 4 * π * ρs * rs ^ 3 * logSubRatio (r / rs)) atTop atTop :=
    (tendsto_logSubRatio_atTop.comp (tendsto_id.atTop_div_const hrs)).const_mul_atTop
      (by positivity)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with r hr
  exact (massWithin_nfw ρs hrs hr).symm

/-- **The rotation curve of the profile** grows up to a single maximum, at a radius between
`2.1 r_s` and `2.2 r_s`, and then falls to zero. -/
theorem nfw_rotationCurve (hG : 0 < G) (hρ : 0 < ρs) (hrs : 0 < rs) :
    ∃ c ∈ Ioo (21 / 10 : ℝ) (22 / 10),
      StrictMonoOn (circularSpeedSq G (massWithin (nfwDensity ρs rs))) (Ioc 0 (c * rs))
      ∧ StrictAntiOn (circularSpeedSq G (massWithin (nfwDensity ρs rs))) (Ici (c * rs))
      ∧ Tendsto (circularSpeedSq G (massWithin (nfwDensity ρs rs))) atTop (𝓝 0) := by
  obtain ⟨c, hc, hm, ha⟩ := exists_logSubRatio_div_max
  have hc0 : 0 < c := lt_trans (by norm_num) hc.1
  set K := G * (4 * π * ρs * rs ^ 2) with hK
  have hK0 : 0 < K := by positivity
  have he : ∀ r, 0 < r → circularSpeedSq G (massWithin (nfwDensity ρs rs)) r
      = K * (logSubRatio (r / rs) / (r / rs)) := fun r hr => by
    have := hrs.ne'
    rw [circularSpeedSq, massWithin_nfw ρs hrs hr.le, hK]
    field_simp
  refine ⟨c, hc, fun a ha' b hb hab => ?_, fun a ha' b hb hab => ?_, ?_⟩
  · rw [he a ha'.1, he b hb.1]
    refine mul_lt_mul_of_pos_left (hm ⟨div_pos ha'.1 hrs, ?_⟩ ⟨div_pos hb.1 hrs, ?_⟩
      (div_lt_div_of_pos_right hab hrs)) hK0
    · exact (div_le_iff₀ hrs).2 ha'.2
    · exact (div_le_iff₀ hrs).2 hb.2
  · have hcr : 0 < c * rs := mul_pos hc0 hrs
    rw [he a (hcr.trans_le ha'), he b (hcr.trans_le hb)]
    exact mul_lt_mul_of_pos_left (ha ((le_div_iff₀ hrs).2 ha') ((le_div_iff₀ hrs).2 hb)
      (div_lt_div_of_pos_right hab hrs)) hK0
  · have h := (tendsto_logSubRatio_div_atTop.comp (tendsto_id.atTop_div_const hrs)).const_mul K
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    exact (he r hr).symm

end PhysicsMath.Astrophysics.DarkMatter
