module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhysicsMath.Mathematics.InverseOnOpen
public import PhysicsMath.Mathematics.PrimitiveOnInterval
public import PhysicsMath.Relativity.ClassicalTests.Uniqueness

/-!
# Light rays that fall inwards all the way

If `h(r) = 1 - b² (1 - r_s/r)/r²` is positive for all `r > ρ ≥ r_s`, there is a light ray with the
impact parameter `b` that comes from infinity and whose radius decreases through every value
`r > ρ`, with `r' = -√h(r)`. For `b < b_c = (3√3/2) r_s` this holds with `ρ = r_s`: the ray falls
to the horizon. For `b = b_c` it holds with `ρ = 3 r_s/2`: the ray approaches the photon sphere
for all `λ`.

## Physical assumptions
- Light moves on null geodesics (`General/Postulates.lean`).

## Main definitions
- `criticalImpact rs`: `b_c = (3√3/2) r_s`
- `lightRadialSq rs b r`: `1 - b² (1 - r_s/r)/r²`

## Main results
- `sq_criticalImpact_mul_le`: `b_c² (1 - r_s/r)/r² ≤ 1`
- `exists_infallingRay`
- `exists_infallingRay_critical`: with `b = b_c`, for all parameter values

## References
- R. M. Wald, *General Relativity*, §6.3
-/

@[expose] public section

open Real Set Filter Function intervalIntegral MeasureTheory PhysicsMath.Mathematics
open PhysicsMath.Relativity.General PhysicsMath.Relativity.BlackHoles
open scoped Topology Interval

namespace PhysicsMath.Relativity.ClassicalTests

variable {rs b ρ r : ℝ} {hrs : 0 ≤ rs}

/-- The **critical impact parameter** `b_c = (3√3/2) r_s`. -/
noncomputable def criticalImpact (rs : ℝ) : ℝ := 3 * √3 / 2 * rs

/-- `(r'/E)² = 1 - b² (1 - r_s/r)/r²` for light with the impact parameter `b`. -/
noncomputable def lightRadialSq (rs b r : ℝ) : ℝ := 1 - b ^ 2 * ((1 - rs / r) / r ^ 2)

theorem sq_criticalImpact (rs : ℝ) : criticalImpact rs ^ 2 = 27 * rs ^ 2 / 4 := by
  rw [criticalImpact, mul_pow, div_pow, mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

theorem criticalImpact_nonneg (hrs : 0 ≤ rs) : 0 ≤ criticalImpact rs :=
  mul_nonneg (by positivity) hrs

/-- `h(r) = (r - 3 r_s/2)² (r + 3 r_s)/r³` for `b = b_c`. -/
theorem lightRadialSq_critical (hr : r ≠ 0) :
    lightRadialSq rs (criticalImpact rs) r = (r - 3 * rs / 2) ^ 2 * (r + 3 * rs) / r ^ 3 := by
  rw [lightRadialSq, sq_criticalImpact]
  field_simp
  ring

/-- The height of the effective potential of light is at most `1/b_c²`. -/
theorem sq_criticalImpact_mul_le (hrs : 0 ≤ rs) (hr : 0 < r) :
    criticalImpact rs ^ 2 * ((1 - rs / r) / r ^ 2) ≤ 1 := by
  have h : 0 ≤ lightRadialSq rs (criticalImpact rs) r := by
    rw [lightRadialSq_critical hr.ne']
    have : 0 ≤ r + 3 * rs := by linarith
    positivity
  unfold lightRadialSq at h
  linarith

/-- Below the critical impact parameter `h > 0` outside the horizon. -/
theorem lightRadialSq_pos_of_lt (hrs : 0 ≤ rs) (hb : 0 ≤ b) (hbc : b < criticalImpact rs)
    (hr : rs < r) : 0 < lightRadialSq rs b r := by
  have hr0 : 0 < r := lt_of_le_of_lt hrs hr
  have hf : 0 < (1 - rs / r) / r ^ 2 :=
    div_pos (sub_pos.2 ((div_lt_one hr0).2 hr)) (pow_pos hr0 2)
  have h1 := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hbc hb two_ne_zero) hf
  have h2 := sq_criticalImpact_mul_le hrs hr0
  unfold lightRadialSq
  linarith

/-- At the critical impact parameter `h > 0` outside the photon sphere. -/
theorem lightRadialSq_critical_pos (hrs : 0 < rs) (hr : 3 * rs / 2 < r) :
    0 < lightRadialSq rs (criticalImpact rs) r := by
  have hr0 : 0 < r := lt_trans (by positivity) hr
  rw [lightRadialSq_critical hr0.ne']
  have h1 : 0 < r - 3 * rs / 2 := sub_pos.2 hr
  have h2 : 0 < r + 3 * rs := by linarith
  positivity

private theorem continuousOn_inv_sqrt_lightRadialSq {s : Set ℝ} (h0 : ∀ z ∈ s, z ≠ 0)
    (hpos : ∀ z ∈ s, 0 < lightRadialSq rs b z) :
    ContinuousOn (fun z => (√(lightRadialSq rs b z))⁻¹) s := by
  have h1 : ContinuousOn (fun z => lightRadialSq rs b z) s := by
    refine continuousOn_const.sub (continuousOn_const.mul ?_)
    exact (continuousOn_const.sub (continuousOn_const.div continuousOn_id h0)).div
      (continuousOn_id.pow 2) fun r hr => pow_ne_zero 2 (h0 r hr)
  exact h1.sqrt.inv₀ fun r hr => (sqrt_pos.2 (hpos r hr)).ne'

/-- The parameter `∫ dr/√h` grows without bound with the radius, since `h ≤ 1`. -/
private theorem exists_neg_integral_lt (hrs : 0 ≤ rs) (hρ : rs ≤ ρ)
    (hpos : ∀ r, ρ < r → 0 < lightRadialSq rs b r) {R₀ : ℝ} (hR₀ : ρ < R₀) (Λ : ℝ) :
    ∃ R, ρ < R ∧ -∫ z in R₀..R, (√(lightRadialSq rs b z))⁻¹ < Λ := by
  have hρ0 : 0 ≤ ρ := hrs.trans hρ
  set R := R₀ + |Λ| + 1 with hR
  have hR1 : R₀ ≤ R := by
    have := abs_nonneg Λ
    linarith
  have hsub : uIcc R₀ R ⊆ Ioi ρ := by
    rw [uIcc_of_le hR1]
    exact fun z hz => lt_of_lt_of_le hR₀ hz.1
  have hge : ∀ z ∈ Icc R₀ R, (1 : ℝ) ≤ (√(lightRadialSq rs b z))⁻¹ := fun z hz => by
    have hz' : ρ < z := lt_of_lt_of_le hR₀ hz.1
    have hz0 : 0 < z := lt_of_le_of_lt hρ0 hz'
    have hf : 0 ≤ (1 - rs / z) / z ^ 2 :=
      div_nonneg (sub_nonneg.2 ((div_le_one hz0).2 (hρ.trans hz'.le))) (sq_nonneg _)
    refine (one_le_inv₀ (sqrt_pos.2 (hpos z hz'))).2 (sqrt_le_one.2 ?_)
    unfold lightRadialSq
    linarith [mul_nonneg (sq_nonneg b) hf]
  have hcont : ContinuousOn (fun z => (√(lightRadialSq rs b z))⁻¹) (Ioi ρ) :=
    continuousOn_inv_sqrt_lightRadialSq (fun z hz => (lt_of_le_of_lt hρ0 hz).ne') hpos
  have h1 := integral_mono_on (μ := volume) (f := fun _ => (1 : ℝ)) hR1 intervalIntegrable_const
    (hcont.mono hsub).intervalIntegrable hge
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h1
  refine ⟨R, lt_of_lt_of_le hR₀ hR1, ?_⟩
  linarith [le_abs_self (-Λ), neg_abs_le Λ, abs_neg Λ, le_abs_self Λ]

/-- A radius that falls with `r' = -√h(r)` outside the horizon is the radius of a null geodesic
with `E = 1` and `L = b`. -/
private theorem exists_geodesic_of_radius (hrs : 0 ≤ rs) {S : Set ℝ} (hSo : IsOpen S)
    (hSc : IsPreconnected S) (h0S : (0 : ℝ) ∈ S) {τ : ℝ → ℝ} (hrτ : ∀ l ∈ S, rs < τ l)
    (hpos : ∀ l ∈ S, 0 < lightRadialSq rs b (τ l))
    (hdτ : ∀ l ∈ S, HasDerivAt τ (-√(lightRadialSq rs b (τ l))) l) :
    ∃ x : ℝ → Fin 4 → ℝ, (∀ l, x l 1 = τ l) ∧ IsEquatorialGeodesic rs hrs 0 x S
      ∧ ∀ l ∈ S, deriv x l 1 = -√(lightRadialSq rs b (x l 1))
        ∧ BlackHoles.energy rs x l = 1 ∧ BlackHoles.angularMomentum x l = b := by
  have hsq : ∀ l ∈ S, 0 < √(lightRadialSq rs b (τ l)) := fun l hl => sqrt_pos.2 (hpos l hl)
  have hτ0 : ∀ l ∈ S, τ l ≠ 0 := fun l hl => (lt_of_le_of_lt hrs (hrτ l hl)).ne'
  have hf : ∀ l ∈ S, 1 - rs / τ l ≠ 0 := fun l hl => by
    have h1 : 0 < τ l := lt_of_le_of_lt hrs (hrτ l hl)
    exact (sub_pos.2 ((div_lt_one h1).2 (hrτ l hl))).ne'
  have hτc : ContinuousOn τ S := fun l hl => (hdτ l hl).continuousAt.continuousWithinAt
  have hTc : ContinuousOn (fun l => 1 / (1 - rs / τ l)) S :=
    continuousOn_const.div (continuousOn_const.sub (continuousOn_const.div hτc hτ0)) hf
  have hφc : ContinuousOn (fun l => b / τ l ^ 2) S :=
    continuousOn_const.div (hτc.pow 2) fun l hl => pow_ne_zero 2 (hτ0 l hl)
  have hgeo := isEquatorialGeodesic_of_equations (rs := rs) (η := 0) (E := 1) (L := b) hrs hSo hSc
    (T := fun l => ∫ u in (0 : ℝ)..l, 1 / (1 - rs / τ u)) (r := τ)
    (p := fun l => -√(lightRadialSq rs b (τ l))) (φ := fun l => ∫ u in (0 : ℝ)..l, b / τ u ^ 2)
    hrτ hdτ
    (fun l hl => by
      have hr := hτ0 l hl
      have hh : HasDerivAt (lightRadialSq rs b)
          (2 * (b ^ 2 * (τ l - 3 * rs / 2) / τ l ^ 4)) (τ l) := by
        have h1 := (((hasDerivAt_lapse rs hr).fun_div (hasDerivAt_pow 2 (τ l))
          (pow_ne_zero 2 hr)).const_mul (b ^ 2)).const_sub 1
        refine h1.congr_deriv ?_
        push_cast
        field_simp
        ring
      have hq := hsq l hl
      refine (((hh.comp l (hdτ l hl)).sqrt (hpos l hl).ne').neg).congr_deriv ?_
      rw [radialAcceleration, Function.comp_apply]
      have := hq.ne'
      field_simp
      ring)
    (fun l hl => hasDerivAt_integral_of_continuousOn hSo hSc h0S hTc hl)
    (fun l hl => hasDerivAt_integral_of_continuousOn hSo hSc h0S hφc hl)
    (fun l hl => by
      have hr := hτ0 l hl
      rw [neg_sq, sq_sqrt (hpos l hl).le, effectivePotential, lightRadialSq]
      ring)
  set x : ℝ → Fin 4 → ℝ := fun l => ![∫ u in (0 : ℝ)..l, 1 / (1 - rs / τ u), τ l, π / 2,
    ∫ u in (0 : ℝ)..l, b / τ u ^ 2] with hx
  have hx1 : ∀ l, x l 1 = τ l := fun l => by simp [hx]
  refine ⟨x, hx1, hgeo, fun l hl => ?_⟩
  have hdr : deriv x l 1 = -√(lightRadialSq rs b (τ l)) :=
    (hgeo.hasDerivAt_radius hl).unique (by simpa only [hx1] using hdτ l hl)
  refine ⟨by rw [hdr, hx1], ?_, ?_⟩
  · have h0 : deriv x l 0 = 1 / (1 - rs / τ l) :=
      (hasDerivAt_coordinate hgeo.geodesic hl 0).unique
        (hasDerivAt_integral_of_continuousOn hSo hSc h0S hTc hl)
    rw [BlackHoles.energy, hx1, h0, mul_one_div_cancel (hf l hl)]
  · have h3 : deriv x l 3 = b / τ l ^ 2 :=
      (hasDerivAt_coordinate hgeo.geodesic hl 3).unique
        (hasDerivAt_integral_of_continuousOn hSo hSc h0S hφc hl)
    rw [hgeo.angularMomentum_apply hl, hx1, h3, mul_div_cancel₀ _ (pow_ne_zero 2 (hτ0 l hl))]

/-- **The infalling ray**: if `h > 0` on `(ρ, ∞)`, there is a null geodesic with `E = 1`, `L = b`
on an interval `S` of parameter values that reaches back to `-∞`, on which `r' = -√h(r) < 0` and
the radius takes every value `R > ρ`. At `λ = 0` it is at `R₀`. The last statement says how `λ`
depends on the radius. -/
theorem exists_infallingRay (hrs : 0 ≤ rs) (hρ : rs ≤ ρ) (hpos : ∀ r, ρ < r →
    0 < lightRadialSq rs b r) {R₀ : ℝ} (hR₀ : ρ < R₀) :
    ∃ x : ℝ → Fin 4 → ℝ, ∃ S : Set ℝ, IsEquatorialGeodesic rs hrs 0 x S
      ∧ (∀ l ∈ S, ρ < x l 1 ∧ deriv x l 1 = -√(lightRadialSq rs b (x l 1))
        ∧ BlackHoles.energy rs x l = 1 ∧ BlackHoles.angularMomentum x l = b)
      ∧ (∀ Λ, ∃ l ∈ S, l < Λ) ∧ Tendsto (fun l => x l 1) atBot atTop
      ∧ ∀ R, ρ < R → (-∫ z in R₀..R, (√(lightRadialSq rs b z))⁻¹) ∈ S
        ∧ x (-∫ z in R₀..R, (√(lightRadialSq rs b z))⁻¹) 1 = R := by
  have hρ0 : 0 ≤ ρ := hrs.trans hρ
  have hsq : ∀ r ∈ Ioi ρ, 0 < √(lightRadialSq rs b r) := fun r hr => sqrt_pos.2 (hpos r hr)
  have hr0 : ∀ r ∈ Ioi ρ, r ≠ 0 := fun r hr => (lt_of_le_of_lt hρ0 hr).ne'
  have hcont : ContinuousOn (fun z => (√(lightRadialSq rs b z))⁻¹) (Ioi ρ) :=
    continuousOn_inv_sqrt_lightRadialSq hr0 hpos
  set lam : ℝ → ℝ := fun r => -∫ z in R₀..r, (√(lightRadialSq rs b z))⁻¹ with hlam
  have hdlam : ∀ r ∈ Ioi ρ, HasDerivAt lam (-(√(lightRadialSq rs b r))⁻¹) r := fun r hr =>
    (hasDerivAt_integral_of_continuousOn isOpen_Ioi isPreconnected_Ioi hR₀ hcont hr).neg
  have hanti : StrictAntiOn lam (Ioi ρ) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi _)
      (fun r hr => (hdlam r hr).continuousAt.continuousWithinAt) fun r hr => ?_
    rw [interior_Ioi] at hr
    rw [(hdlam r hr).deriv]
    exact neg_neg_of_pos (inv_pos.2 (hsq r hr))
  have hinj := hanti.injOn
  set S : Set ℝ := lam '' Ioi ρ with hS
  have hSo : IsOpen S := isOpen_image_of_injOn isOpen_Ioi
    (fun r hr => (hdlam r hr).continuousAt.continuousWithinAt) hinj
  have hSc : IsPreconnected S := isPreconnected_Ioi.image _
    fun r hr => (hdlam r hr).continuousAt.continuousWithinAt
  set τ := invFunOn lam (Ioi ρ) with hτ
  have hτmem : ∀ l ∈ S, ρ < τ l := fun l hl => invFunOn_mem hl
  have hlamτ : ∀ l ∈ S, lam (τ l) = l := fun l hl => invFunOn_eq hl
  have hτlam : ∀ r ∈ Ioi ρ, τ (lam r) = r := fun r hr => hinj.leftInvOn_invFunOn hr
  have hdτ : ∀ l ∈ S, HasDerivAt τ (-√(lightRadialSq rs b (τ l))) l := fun l hl => by
    have h := hasDerivAt_invFunOn isOpen_Ioi hinj hdlam
      (fun r hr => neg_ne_zero.2 (inv_ne_zero (hsq r hr).ne')) hl
    rw [inv_neg, inv_inv] at h
    exact h
  have h0S : (0 : ℝ) ∈ S := ⟨R₀, hR₀, by simp [hlam]⟩
  have hrτ : ∀ l ∈ S, rs < τ l := fun l hl => lt_of_le_of_lt hρ (hτmem l hl)
  obtain ⟨x, hx1, hgeo, hx⟩ := exists_geodesic_of_radius hrs hSo hSc h0S hrτ
    (fun l hl => hpos _ (hτmem l hl)) hdτ
  have hmem : ∀ R, ρ < R → lam R ∈ S ∧ x (lam R) 1 = R := fun R hR =>
    ⟨⟨R, hR, rfl⟩, by rw [hx1, hτlam R hR]⟩
  -- the affine parameter is unbounded below
  have hunb : ∀ Λ, ∃ l ∈ S, l < Λ := fun Λ => by
    obtain ⟨R, hR, h⟩ := exists_neg_integral_lt hrs hρ hpos hR₀ Λ
    exact ⟨_, (hmem R hR).1, h⟩
  refine ⟨x, S, hgeo, fun l hl => ⟨by rw [hx1]; exact hτmem l hl, hx l hl⟩, hunb, ?_, hmem⟩
  · rw [tendsto_atTop]
    intro M
    set R := max M (ρ + 1) with hR
    have hRρ : ρ < R := lt_of_lt_of_le (lt_add_one ρ) (le_max_right _ _)
    obtain ⟨hRS, hxR⟩ := hmem R hRρ
    filter_upwards [eventually_le_atBot (lam R)] with l hl
    have hlS : l ∈ S := by
      obtain ⟨l', hl', h'⟩ := hunb l
      exact hSc.ordConnected.out hl' hRS ⟨h'.le, hl⟩
    have h1 : lam (τ l) ≤ lam R := by rwa [hlamτ l hlS]
    have h2 := (hanti.le_iff_ge (hτmem l hlS) hRρ).1 h1
    rw [hx1]
    exact (le_max_left _ _).trans h2

/-- **The ray with the critical impact parameter** exists for all parameter values: it comes from
infinity and its radius stays above `3 r_s/2` for all `λ`. -/
theorem exists_infallingRay_critical (hrs : 0 < rs) :
    ∃ x : ℝ → Fin 4 → ℝ, IsEquatorialGeodesic rs hrs.le 0 x univ
      ∧ (∀ l, 3 * rs / 2 < x l 1 ∧ BlackHoles.energy rs x l = 1
        ∧ BlackHoles.angularMomentum x l = criticalImpact rs)
      ∧ Tendsto (fun l => x l 1) atBot atTop := by
  set ρ := 3 * rs / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρrs : rs ≤ ρ := by
    rw [hρ]
    linarith
  have hpos : ∀ r, ρ < r → 0 < lightRadialSq rs (criticalImpact rs) r := fun r hr =>
    lightRadialSq_critical_pos hrs hr
  obtain ⟨x, S, hgeo, hx, hunb, htop, hmem⟩ :=
    exists_infallingRay (R₀ := 2 * ρ) hrs.le hρrs hpos (by linarith)
  have hS : S = univ := by
    refine eq_univ_of_forall fun l => ?_
    -- the parameter at the radius `R` diverges as `R → ρ`
    set R := ρ + ρ * exp (-(2 * |l| / ρ)) with hR
    have hexp : exp (-(2 * |l| / ρ)) ≤ 1 := by
      rw [exp_le_one_iff, neg_nonpos]
      positivity
    have hRρ : ρ < R := lt_add_of_pos_right _ (mul_pos hρ0 (exp_pos _))
    have hR2 : R ≤ 2 * ρ := by
      have := mul_le_of_le_one_right hρ0.le hexp
      linarith
    have hsub : uIcc R (2 * ρ) ⊆ Ioi ρ := by
      rw [uIcc_of_le hR2]
      exact fun z hz => lt_of_lt_of_le hRρ hz.1
    have hge : ∀ z ∈ Icc R (2 * ρ),
        ρ / 2 * (z - ρ)⁻¹ ≤ (√(lightRadialSq rs (criticalImpact rs) z))⁻¹ := fun z hz => by
      have hz' : ρ < z := lt_of_lt_of_le hRρ hz.1
      have hz0 : 0 < z := hρ0.trans hz'
      have hzρ : 0 < z - ρ := sub_pos.2 hz'
      have h1 : lightRadialSq rs (criticalImpact rs) z ≤ (2 / ρ * (z - ρ)) ^ 2 := by
        rw [lightRadialSq_critical hz0.ne', ← hρ]
        have h2 : (z + 3 * rs) / z ^ 3 ≤ (2 / ρ) ^ 2 := by
          have h3 : z + 3 * rs ≤ 3 * z := by linarith
          rw [div_pow, div_le_div_iff₀ (pow_pos hz0 3) (pow_pos hρ0 2)]
          have h4 : ρ ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hρ0.le hz'.le 2
          have h5 := mul_le_mul h3 h4 (sq_nonneg _) (by positivity)
          have h6 : 0 ≤ z ^ 3 := pow_nonneg hz0.le 3
          nlinarith
        have h7 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (z - ρ))
        rw [mul_div_assoc]
        exact h7.trans_eq (by ring)
      have h8 : √(lightRadialSq rs (criticalImpact rs) z) ≤ 2 / ρ * (z - ρ) := by
        rw [sqrt_le_left (mul_nonneg (by positivity) hzρ.le)]
        exact h1
      have h9 := inv_anti₀ (sqrt_pos.2 (hpos z hz')) h8
      rwa [mul_inv, inv_div] at h9
    have hci : ContinuousOn (fun z => (√(lightRadialSq rs (criticalImpact rs) z))⁻¹)
        (uIcc R (2 * ρ)) :=
      continuousOn_inv_sqrt_lightRadialSq (fun z hz => (hρ0.trans (hsub hz)).ne')
        fun z hz => hpos z (hsub hz)
    have hlog : ∫ z in R..(2 * ρ), ρ / 2 * (z - ρ)⁻¹ = |l| := by
      have h1 := integral_comp_sub_right (a := R) (b := 2 * ρ) (fun u => u⁻¹) ρ
      have h2 : 0 < R - ρ := sub_pos.2 hRρ
      have e1 : 2 * ρ - ρ = ρ := by ring
      have e2 : R - ρ = ρ * exp (-(2 * |l| / ρ)) := by
        rw [hR]
        ring
      rw [intervalIntegral.integral_const_mul, h1, e1, integral_inv_of_pos h2 hρ0, e2,
        div_mul_cancel_left₀ hρ0.ne', ← exp_neg, neg_neg, log_exp]
      have := hρ0.ne'
      field_simp
    have hi : IntervalIntegrable (fun z => ρ / 2 * (z - ρ)⁻¹) volume R (2 * ρ) := by
      refine ContinuousOn.intervalIntegrable (continuousOn_const.mul
        ((continuousOn_id.sub continuousOn_const).inv₀ fun z hz => ?_))
      exact (sub_pos.2 (hsub hz)).ne'
    have h1 := integral_mono_on hR2 hi hci.intervalIntegrable hge
    rw [hlog] at h1
    have h2 : l ≤ -∫ z in (2 * ρ)..R, (√(lightRadialSq rs (criticalImpact rs) z))⁻¹ := by
      rw [← integral_symm]
      exact (le_abs_self l).trans h1
    obtain ⟨l', hl', h'⟩ := hunb l
    exact hgeo.isPreconnected.ordConnected.out hl' (hmem R hRρ).1 ⟨h'.le, h2⟩
  subst hS
  exact ⟨x, hgeo, fun l => ⟨(hx l trivial).1, (hx l trivial).2.2.1, (hx l trivial).2.2.2⟩, htop⟩

end PhysicsMath.Relativity.ClassicalTests
