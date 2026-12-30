module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import PhysicsMath.Mathematics.PrimitiveOnInterval
public import PhysicsMath.Relativity.ClassicalTests.LightRay

/-!
# The delay of radar echoes

Along the light ray with the closest approach `r₀` the coordinate time between `r₀` and `R` is

`∫_{r₀}^R dr/((1 - r_s/r) √(1 - (r₀²/r²) (1 - r_s/r)/(1 - r_s/r₀)))`.

It is larger than `√(R² - r₀²)`, and the excess divided by `r_s` tends for `r_s → 0` to
`ln((R + √(R² - r₀²))/r₀) + ½ √((R - r₀)/(R + r₀))`.

## Physical assumptions
- Light moves on null geodesics (`General/Postulates.lean`).

## Main definitions
- `radarTime rs r₀ R`

## Main results
- `IsLightRay.exists_time_eq_radarTime`: this is the time along the geodesic
- `sqrt_lt_radarTime`
- `tendsto_radarTime_excess`

## References
- I. I. Shapiro, *Fourth Test of General Relativity*, Phys. Rev. Lett. 13, 789 (1964)
- C. M. Will, *The Confrontation between General Relativity and Experiment*, Living Rev.
  Relativ. 17, 4 (2014)
-/

@[expose] public section

open Real Set Filter intervalIntegral MeasureTheory PhysicsMath.Mathematics
open PhysicsMath.Relativity.General PhysicsMath.Relativity.BlackHoles
open scoped Topology Interval

namespace PhysicsMath.Relativity.ClassicalTests

variable {rs r₀ R x c : ℝ} {hrs : 0 ≤ rs} {y : ℝ → Fin 4 → ℝ} {τ : ℝ → ℝ}

/-- The coordinate time of light between the closest approach `r₀` and the radius `R`. -/
noncomputable def radarTime (rs r₀ R : ℝ) : ℝ :=
  ∫ r in r₀..R, ((1 - rs / r) * √(1 - r₀ ^ 2 / r ^ 2 * ((1 - rs / r) / (1 - rs / r₀))))⁻¹

/-- `√(1-x)/((1 - x c) √(1 - x (c + 1/(1+c))))`, the factor by which the time per parameter differs
from the one without a mass. -/
private noncomputable def timeFactor (x c : ℝ) : ℝ := √(1 - x) * rayWeight x c / (1 - x * c)

private theorem one_add_le_timeFactor (hx : 0 ≤ x) (hx' : x < 2 / 3) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    1 + x * c ≤ timeFactor x c := by
  have h1x : 0 < 1 - x := by linarith
  have hQ := lightLapse_pos hx hx' hc hc1
  have hle : lightLapse x c ≤ 1 - x := by
    have := mul_le_mul_of_nonneg_left (one_le_add_inv_one_add hc) hx
    unfold lightLapse
    linarith
  have hw : 1 ≤ √(1 - x) * rayWeight x c := by
    rw [rayWeight, ← div_eq_mul_inv, one_le_div (sqrt_pos.2 hQ)]
    exact sqrt_le_sqrt hle
  have hxc : x * c ≤ x := mul_le_of_le_one_right hx hc1
  have hf : 0 < 1 - x * c := by linarith
  refine le_trans ?_ (div_le_div_of_nonneg_right hw hf.le)
  rw [le_div_iff₀ hf]
  nlinarith [sq_nonneg (x * c)]

private theorem timeFactor_le (hx : 0 ≤ x) (hx' : x ≤ 1 / 3) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    timeFactor x c ≤ 1 + 4 * x := by
  have hy0 : 0 ≤ x * (c + (1 + c)⁻¹) :=
    mul_nonneg hx (zero_le_one.trans (one_le_add_inv_one_add hc))
  have hy1 : x * (c + (1 + c)⁻¹) ≤ 3 / 2 * x := by
    have := mul_le_mul_of_nonneg_left (add_inv_one_add_le hc hc1) hx
    linarith
  have hw : rayWeight x c ≤ 1 + 3 / 2 * x := by
    refine (inv_sqrt_one_sub_le_sq hy0 (by linarith)).trans ?_
    have h2 := pow_le_pow_left₀ hy0 hy1 2
    have h3 : x ^ 2 ≤ x * (1 / 3) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left hx' hx
    linarith
  have hxc : x * c ≤ x := mul_le_of_le_one_right hx hc1
  have hf : 0 < 1 - x * c := by linarith
  have hw0 : 0 ≤ rayWeight x c := inv_nonneg.2 (sqrt_nonneg _)
  have h1 : √(1 - x) * rayWeight x c ≤ 1 + 3 / 2 * x :=
    (mul_le_of_le_one_left hw0 (sqrt_le_one.2 (by linarith))).trans hw
  rw [timeFactor, div_le_iff₀ hf]
  refine h1.trans ?_
  have h4 : x * c ≤ 1 / 3 := hxc.trans hx'
  have h5 := mul_le_mul_of_nonneg_left h4 hx
  nlinarith

private theorem continuousOn_timeFactor (hx : 0 ≤ x) (hx' : x < 2 / 3) {f : ℝ → ℝ} {S : Set ℝ}
    (hf : ContinuousOn f S) (h01 : ∀ a ∈ S, f a ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun a => timeFactor x (f a)) S := by
  refine (continuousOn_const.mul (continuousOn_rayWeight hx hx' hf h01)).div
    (continuousOn_const.sub (continuousOn_const.mul hf)) fun a ha => ?_
  have := mul_le_of_le_one_right hx (h01 a ha).2
  exact (show 0 < 1 - x * f a by linarith).ne'

private theorem cos_mem_Icc_of_mem {T a : ℝ} (hT : T < π / 2) (ha : a ∈ Icc 0 T) :
    cos a ∈ Icc (0 : ℝ) 1 ∧ cos T ≤ cos a := by
  have h1 : a ∈ Icc (-(π / 2)) (π / 2) := ⟨by linarith [pi_pos, ha.1], by linarith [ha.2]⟩
  exact ⟨⟨cos_nonneg_of_mem_Icc h1, cos_le_one a⟩,
    cos_le_cos_of_nonneg_of_le_pi ha.1 (by linarith [pi_pos]) ha.2⟩

/-- The identity behind the change of variables: with `c = r₀/r`,
`(1 - x (c + 1/(1+c))) (1 - c²) = (1 - x) (1 - c² (1 - x c)/(1 - x))`. -/
private theorem lightLapse_mul_one_sub_sq (h1x : 1 - x ≠ 0) (hc : 1 + c ≠ 0) :
    lightLapse x c * (1 - c ^ 2) = (1 - x) * (1 - c ^ 2 * ((1 - x * c) / (1 - x))) := by
  rw [lightLapse]
  field_simp
  ring

/-- `radarTime` is the integral over the parameter `t` with `r = r₀/cos t`, and the integrand is
integrable. -/
private theorem radarTime_eq (hrs : 0 ≤ rs) (h₀ : 3 * rs / 2 < r₀) (hR : r₀ < R) :
    IntervalIntegrable (fun r => ((1 - rs / r)
        * √(1 - r₀ ^ 2 / r ^ 2 * ((1 - rs / r) / (1 - rs / r₀))))⁻¹) volume r₀ R
      ∧ radarTime rs r₀ R
        = r₀ * ∫ a in (0 : ℝ)..(arccos (r₀ / R)), timeFactor (rs / r₀) (cos a) / cos a ^ 2 := by
  obtain ⟨hr₀, hx, hx'⟩ := closestApproach_bounds hrs h₀
  set x := rs / r₀ with hxdef
  have h1x : 0 < 1 - x := by linarith
  set h : ℝ → ℝ := fun a => timeFactor x (cos a) / cos a ^ 2 with hh
  have hI : ∀ a ∈ Ioo (-(π / 2)) (π / 2), 0 < cos a := fun a ha => cos_pos_of_mem_Ioo ha
  have hhc : ContinuousOn h (Ioo (-(π / 2)) (π / 2)) := by
    refine (continuousOn_timeFactor hx hx' continuousOn_cos fun a ha =>
      ⟨(hI a ha).le, cos_le_one a⟩).div (continuousOn_cos.pow 2) fun a ha =>
        pow_ne_zero 2 (hI a ha).ne'
  set G : ℝ → ℝ := fun t => ∫ a in (0 : ℝ)..t, h a with hG
  have hdG : ∀ t ∈ Ioo (-(π / 2)) (π / 2), HasDerivAt G (h t) t := fun t ht =>
    hasDerivAt_integral_of_continuousOn isOpen_Ioo isPreconnected_Ioo
      ⟨by linarith [pi_pos], by positivity⟩ hhc ht
  set F : ℝ → ℝ := fun r => r₀ * G (arccos (r₀ / r)) with hF
  have hq : ∀ r ∈ Icc r₀ R, 0 < r₀ / r ∧ r₀ / r ≤ 1 := fun r hr => by
    have h0 : 0 < r := hr₀.trans_le hr.1
    exact ⟨div_pos hr₀ h0, (div_le_one h0).2 hr.1⟩
  have hmem : ∀ r ∈ Icc r₀ R, arccos (r₀ / r) ∈ Ioo (-(π / 2)) (π / 2) := fun r hr =>
    ⟨lt_of_lt_of_le (by linarith [pi_pos]) (arccos_nonneg _), arccos_lt_pi_div_two.2 (hq r hr).1⟩
  have hFc : ContinuousOn F (Icc r₀ R) := by
    refine continuousOn_const.mul fun r hr => ?_
    have h1 : ContinuousAt (fun r => arccos (r₀ / r)) r :=
      continuous_arccos.continuousAt.comp
        (continuousAt_const.div continuousAt_id (hr₀.trans_le hr.1).ne')
    exact (ContinuousAt.comp (g := G) (f := fun r => arccos (r₀ / r))
      (hdG _ (hmem r hr)).continuousAt h1).continuousWithinAt
  set f : ℝ → ℝ := fun r => ((1 - rs / r)
    * √(1 - r₀ ^ 2 / r ^ 2 * ((1 - rs / r) / (1 - rs / r₀))))⁻¹ with hf
  have hxq : ∀ r, rs / r = x * (r₀ / r) := fun r => by
    rw [hxdef, div_mul_div_cancel₀ hr₀.ne']
  have hdF : ∀ r ∈ Ioo r₀ R, HasDerivAt F (f r) r ∧ 0 ≤ f r := fun r hr => by
    have h0 : 0 < r := hr₀.trans hr.1
    set c := r₀ / r with hc
    have hc0 : 0 < c := div_pos hr₀ h0
    have hc1 : c < 1 := (div_lt_one h0).2 hr.1
    have hsq : 0 < 1 - c ^ 2 := sub_pos.2 (pow_lt_one₀ hc0.le hc1 two_ne_zero)
    have hQ := lightLapse_pos hx hx' hc0.le hc1.le
    have hfc : 0 < 1 - x * c := by
      have := mul_le_of_le_one_right hx hc1.le
      linarith
    have hfr : f r = ((1 - x * c) * (√(lightLapse x c) * √(1 - c ^ 2) / √(1 - x)))⁻¹ := by
      have e1 : r₀ ^ 2 / r ^ 2 = c ^ 2 := by rw [hc, div_pow]
      have e2 : 1 - c ^ 2 * ((1 - x * c) / (1 - x))
          = lightLapse x c * (1 - c ^ 2) / (1 - x) := by
        rw [lightLapse_mul_one_sub_sq h1x.ne' (by positivity),
          mul_div_cancel_left₀ _ h1x.ne']
      simp only [hf]
      rw [hxq r, ← hc, ← hxdef, e1, e2, sqrt_div (mul_nonneg hQ.le hsq.le), sqrt_mul hQ.le]
    constructor
    · have hz : HasDerivAt (fun r => r₀ / r) (-(r₀ / r ^ 2)) r := by
        refine ((hasDerivAt_const r r₀).fun_div (hasDerivAt_id r) h0.ne').congr_deriv ?_
        simp only [id_eq]
        ring
      have h1 := (hasDerivAt_arccos (x := c) (by linarith) hc1.ne).comp r hz
      have h2 := ((hdG _ (hmem r (Ioo_subset_Icc_self hr))).comp r h1).const_mul r₀
      refine h2.congr_deriv ?_
      rw [hfr, ← hc]
      simp only [hh, cos_arccos (show -1 ≤ c by linarith) hc1.le, timeFactor, rayWeight]
      have h3 := (sqrt_pos.2 hQ).ne'
      have h4 := (sqrt_pos.2 hsq).ne'
      have h5 := (sqrt_pos.2 h1x).ne'
      have h6 := hfc.ne'
      have h7 := h0.ne'
      have h8 := hr₀.ne'
      have e : r₀ = c * r := by rw [hc, div_mul_cancel₀ _ h7]
      have h9 := hc0.ne'
      rw [e]
      field_simp
    · rw [hfr]
      exact inv_nonneg.2 (mul_nonneg hfc.le
        (div_nonneg (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) (sqrt_nonneg _)))
  have hint : IntervalIntegrable f volume r₀ R := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le]
    exact integrableOn_deriv_of_nonneg hFc (fun r hr => (hdF r hr).1) fun r hr => (hdF r hr).2
  refine ⟨hint, ?_⟩
  have h1 := integral_eq_sub_of_hasDerivAt_of_le hR.le hFc (fun r hr => (hdF r hr).1) hint
  have h2 : F r₀ = 0 := by
    simp only [hF, hG, div_self hr₀.ne', arccos_one, integral_same, mul_zero]
  rw [radarTime, h1, h2, sub_zero]

/-- **The time along the geodesic**: the light ray with the closest approach `r₀` at `λ = 0` reaches
the radius `R > r₀` at some `λ > 0`, and the coordinate time passed is `radarTime rs r₀ R`, the
integral of an integrable function. -/
theorem IsLightRay.exists_time_eq_radarTime (h : IsLightRay rs hrs r₀ y τ)
    (h₀ : 3 * rs / 2 < r₀) (hR : r₀ < R) :
    IntervalIntegrable (fun r => ((1 - rs / r)
        * √(1 - r₀ ^ 2 / r ^ 2 * ((1 - rs / r) / (1 - rs / r₀))))⁻¹) volume r₀ R
      ∧ ∃ l > 0, y l 1 = R ∧ y l 0 - y 0 0 = radarTime rs r₀ R := by
  obtain ⟨hr₀, hx, hx'⟩ := closestApproach_bounds hrs h₀
  obtain ⟨hint, heq⟩ := radarTime_eq hrs h₀ hR
  refine ⟨hint, ?_⟩
  have hR0 : 0 < R := hr₀.trans hR
  have hq0 : 0 < r₀ / R := div_pos hr₀ hR0
  have hq1 : r₀ / R < 1 := (div_lt_one hR0).2 hR
  have hT0 : 0 < arccos (r₀ / R) := arccos_pos.2 hq1
  have hT1 : arccos (r₀ / R) < π / 2 := arccos_lt_pi_div_two.2 hq0
  obtain ⟨l, hl⟩ := h.surj _ ⟨by linarith [pi_pos], hT1⟩
  refine ⟨l, h.strictMono.lt_iff_lt.1 (by rw [h.param_zero, hl]; exact hT0), ?_, ?_⟩
  · rw [h.radius, hl, cos_arccos (by linarith) hq1.le, div_div_cancel₀ hr₀.ne']
  · rw [h.time, h.time, h.param_zero, integral_same, sub_zero, hl, heq,
      ← intervalIntegral.integral_const_mul]
    refine integral_congr fun a _ => ?_
    rw [timeFactor, mul_comm (cos a ^ 2), ← div_div]
    ring

/-- The excess over the time without a mass as an integral over `t`. -/
private theorem radarTime_sub_sqrt (hrs : 0 ≤ rs) (h₀ : 3 * rs / 2 < r₀) (hR : r₀ < R) :
    radarTime rs r₀ R - √(R ^ 2 - r₀ ^ 2)
      = r₀ * ∫ a in (0 : ℝ)..(arccos (r₀ / R)),
          (timeFactor (rs / r₀) (cos a) - 1) / cos a ^ 2 := by
  obtain ⟨hr₀, hx, hx'⟩ := closestApproach_bounds hrs h₀
  have hR0 : 0 < R := hr₀.trans hR
  have hq0 : 0 < r₀ / R := div_pos hr₀ hR0
  have hq1 : r₀ / R < 1 := (div_lt_one hR0).2 hR
  set T := arccos (r₀ / R) with hT
  have hT0 : 0 ≤ T := arccos_nonneg _
  have hT1 : T < π / 2 := arccos_lt_pi_div_two.2 hq0
  have hcosT : cos T = r₀ / R := cos_arccos (by linarith) hq1.le
  have hcos : ∀ a ∈ uIcc 0 T, cos a ≠ 0 := fun a ha => by
    rw [uIcc_of_le hT0] at ha
    exact (hq0.trans_le (hcosT ▸ (cos_mem_Icc_of_mem hT1 ha).2)).ne'
  have hi1 : IntervalIntegrable (fun a => (cos a ^ 2)⁻¹) volume 0 T :=
    ((continuousOn_cos.pow 2).inv₀ fun a ha => pow_ne_zero 2 (hcos a ha)).intervalIntegrable
  have hi2 : IntervalIntegrable (fun a => timeFactor (rs / r₀) (cos a) / cos a ^ 2)
      volume 0 T := by
    refine ((continuousOn_timeFactor hx hx' continuousOn_cos fun a ha => ?_).div
      (continuousOn_cos.pow 2) fun a ha => pow_ne_zero 2 (hcos a ha)).intervalIntegrable
    rw [uIcc_of_le hT0] at ha
    exact (cos_mem_Icc_of_mem hT1 ha).1
  have htan : ∫ a in (0 : ℝ)..T, (cos a ^ 2)⁻¹ = tan T := by
    rw [integral_eq_sub_of_hasDerivAt (f := tan)
      (fun a ha => by
        rw [← one_div]
        exact hasDerivAt_tan (hcos a ha)) hi1, tan_zero, sub_zero]
  have hsqrt : √(R ^ 2 - r₀ ^ 2) = r₀ * tan T := by
    have h1 : 1 - (r₀ / R) ^ 2 = (R ^ 2 - r₀ ^ 2) / R ^ 2 := by
      have := hR0.ne'
      field_simp
    rw [hT, tan_arccos, h1, sqrt_div (by nlinarith), sqrt_sq hR0.le]
    have := hr₀.ne'
    have := hR0.ne'
    field_simp
  have e : (fun a => (timeFactor (rs / r₀) (cos a) - 1) / cos a ^ 2)
      = fun a => timeFactor (rs / r₀) (cos a) / cos a ^ 2 - (cos a ^ 2)⁻¹ := by
    funext a
    rw [sub_div, one_div]
  rw [(radarTime_eq hrs h₀ hR).2, hsqrt, ← hT, e, intervalIntegral.integral_sub hi2 hi1, htan]
  ring

/-- **The echo is delayed**: the time is longer than `√(R² - r₀²)`, the time without a mass. -/
theorem sqrt_lt_radarTime (hrs : 0 < rs) (h₀ : 3 * rs / 2 < r₀) (hR : r₀ < R) :
    √(R ^ 2 - r₀ ^ 2) < radarTime rs r₀ R := by
  obtain ⟨hr₀, -, hx'⟩ := closestApproach_bounds hrs.le h₀
  have hx : 0 < rs / r₀ := div_pos hrs hr₀
  have hR0 : 0 < R := hr₀.trans hR
  have hq0 : 0 < r₀ / R := div_pos hr₀ hR0
  have hq1 : r₀ / R < 1 := (div_lt_one hR0).2 hR
  set T := arccos (r₀ / R) with hT
  have hT0 : 0 < T := arccos_pos.2 hq1
  have hT1 : T < π / 2 := arccos_lt_pi_div_two.2 hq0
  have hcosT : cos T = r₀ / R := cos_arccos (by linarith) hq1.le
  have hcos : ∀ a ∈ Icc 0 T, 0 < cos a := fun a ha =>
    hq0.trans_le (hcosT ▸ (cos_mem_Icc_of_mem hT1 ha).2)
  have hpos : ∀ a ∈ Icc 0 T, 0 < (timeFactor (rs / r₀) (cos a) - 1) / cos a ^ 2 := fun a ha => by
    have h1 := one_add_le_timeFactor hx.le hx' (hcos a ha).le (cos_le_one a)
    have h2 := mul_pos hx (hcos a ha)
    exact div_pos (by linarith) (pow_pos (hcos a ha) 2)
  have hc : ContinuousOn (fun a => (timeFactor (rs / r₀) (cos a) - 1) / cos a ^ 2) (Icc 0 T) :=
    ((continuousOn_timeFactor hx.le hx' continuousOn_cos fun a ha =>
      (cos_mem_Icc_of_mem hT1 ha).1).sub continuousOn_const).div (continuousOn_cos.pow 2)
      fun a ha => pow_ne_zero 2 (hcos a ha).ne'
  have h := intervalIntegral_pos_of_pos_on (hc.intervalIntegrable_of_Icc (μ := volume) hT0.le)
    (fun a ha => hpos a (Ioo_subset_Icc_self ha)) hT0
  have h2 := radarTime_sub_sqrt hrs.le h₀ hR
  rw [← hT] at h2
  have h3 := mul_pos hr₀ h
  linarith

private theorem tendsto_timeFactor_slope :
    Tendsto (fun x => (timeFactor x c - 1) / x) (𝓝[>] 0)
      (𝓝 (-(1 / 2) + c + (c + (1 + c)⁻¹) / 2)) := by
  have h1 : HasDerivAt (fun x : ℝ => √(1 - x)) (-(1 / 2)) 0 := by
    refine (((hasDerivAt_id (0 : ℝ)).const_sub 1).sqrt (by norm_num)).congr_deriv ?_
    norm_num
  have h2 : HasDerivAt (fun x => lightLapse x c) (-(c + (1 + c)⁻¹)) 0 := by
    refine (((hasDerivAt_id (0 : ℝ)).mul_const (c + (1 + c)⁻¹)).const_sub 1).congr_deriv ?_
    ring
  have h3 : HasDerivAt (fun x => rayWeight x c) ((c + (1 + c)⁻¹) / 2) 0 := by
    have h0 : lightLapse 0 c = 1 := by simp [lightLapse]
    refine ((h2.sqrt (by rw [h0]; exact one_ne_zero)).fun_inv
      (by rw [h0, sqrt_one]; exact one_ne_zero)).congr_deriv ?_
    rw [h0, sqrt_one]
    ring
  have h4 : HasDerivAt (fun x : ℝ => 1 - x * c) (-c) 0 := by
    refine (((hasDerivAt_id (0 : ℝ)).mul_const c).const_sub 1).congr_deriv ?_
    ring
  have h := (h1.fun_mul h3).fun_div h4 (by norm_num)
  have e0 : timeFactor 0 c = 1 := by simp [timeFactor, rayWeight, lightLapse]
  have h' : HasDerivAt (fun x => timeFactor x c) (-(1 / 2) + c + (c + (1 + c)⁻¹) / 2) 0 := by
    refine h.congr_deriv ?_
    have e1 : rayWeight 0 c = 1 := by simp [rayWeight, lightLapse]
    rw [e1]
    simp only [sub_zero, sqrt_one, zero_mul]
    ring
  have h'' := h'.tendsto_slope_zero_right
  refine h''.congr fun t => ?_
  rw [zero_add, e0, smul_eq_mul, inv_mul_eq_div]

/-- **The Shapiro delay to first order**: the excess of the time over `√(R² - r₀²)`, divided by
`r_s`, tends to `ln((R + √(R² - r₀²))/r₀) + ½ √((R - r₀)/(R + r₀))` as `r_s → 0`. -/
theorem tendsto_radarTime_excess (hr₀ : 0 < r₀) (hR : r₀ < R) :
    Tendsto (fun rs => (radarTime rs r₀ R - √(R ^ 2 - r₀ ^ 2)) / rs) (𝓝[>] 0)
      (𝓝 (log ((R + √(R ^ 2 - r₀ ^ 2)) / r₀) + √((R - r₀) / (R + r₀)) / 2)) := by
  have hR0 : 0 < R := hr₀.trans hR
  have hq0 : 0 < r₀ / R := div_pos hr₀ hR0
  have hq1 : r₀ / R < 1 := (div_lt_one hR0).2 hR
  set T := arccos (r₀ / R) with hT
  have hT0 : 0 ≤ T := arccos_nonneg _
  have hT1 : T < π / 2 := arccos_lt_pi_div_two.2 hq0
  have hcosT : cos T = r₀ / R := cos_arccos (by linarith) hq1.le
  have hcos : ∀ a ∈ Icc 0 T, r₀ / R ≤ cos a := fun a ha => hcosT ▸ (cos_mem_Icc_of_mem hT1 ha).2
  have hsub : uIoc 0 T ⊆ Icc 0 T := by
    rw [uIoc_of_le hT0]
    exact Ioc_subset_Icc_self
  have hsmall : ∀ᶠ rs : ℝ in 𝓝[>] 0, 0 < rs ∧ rs ≤ r₀ / 3 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (show (0 : ℝ) < r₀ / 3 by positivity))] with rs h1 h2
    exact ⟨h1, h2⟩
  have hx : Tendsto (fun rs : ℝ => rs / r₀) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Continuous fun rs : ℝ => rs / r₀ := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with rs (h : 0 < rs)
      exact div_pos h hr₀
  -- the limit of the integral
  have hlim : Tendsto (fun rs => ∫ a in (0 : ℝ)..T,
        (timeFactor (rs / r₀) (cos a) - 1) / (rs / r₀) / cos a ^ 2) (𝓝[>] 0)
      (𝓝 (∫ a in (0 : ℝ)..T,
        (-(1 / 2) + cos a + (cos a + (1 + cos a)⁻¹) / 2) / cos a ^ 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => 4 / (r₀ / R) ^ 2) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [hsmall] with rs h
      have h1 : 0 ≤ rs / r₀ := div_nonneg h.1.le hr₀.le
      have h2 : rs / r₀ < 2 / 3 := by
        rw [div_lt_iff₀ hr₀]
        linarith [h.2]
      have hc : ContinuousOn
          (fun a => (timeFactor (rs / r₀) (cos a) - 1) / (rs / r₀) / cos a ^ 2) (Icc 0 T) :=
        (((continuousOn_timeFactor h1 h2 continuousOn_cos fun a ha =>
          (cos_mem_Icc_of_mem hT1 ha).1).sub continuousOn_const).div_const _).div
          (continuousOn_cos.pow 2) fun a ha => pow_ne_zero 2 (hq0.trans_le (hcos a ha)).ne'
      exact (hc.mono hsub).aestronglyMeasurable measurableSet_uIoc
    · filter_upwards [hsmall] with rs h
      refine Eventually.of_forall fun a ha => ?_
      have ha' := hsub ha
      have h1 : 0 < rs / r₀ := div_pos h.1 hr₀
      have h2 : rs / r₀ ≤ 1 / 3 := by
        rw [div_le_iff₀ hr₀]
        linarith [h.2]
      have hc0 := hq0.trans_le (hcos a ha')
      have hlo := one_add_le_timeFactor h1.le (by linarith) hc0.le (cos_le_one a)
      have hhi := timeFactor_le h1.le h2 hc0.le (cos_le_one a)
      have h3 := mul_nonneg h1.le hc0.le
      have h4 : 0 ≤ (timeFactor (rs / r₀) (cos a) - 1) / (rs / r₀) :=
        div_nonneg (by linarith) h1.le
      have h5 : (timeFactor (rs / r₀) (cos a) - 1) / (rs / r₀) ≤ 4 := by
        rw [div_le_iff₀ h1]
        linarith
      rw [norm_of_nonneg (div_nonneg h4 (sq_nonneg _))]
      exact div_le_div₀ (by norm_num) h5 (pow_pos hq0 2)
        (pow_le_pow_left₀ hq0.le (hcos a ha') 2)
    · refine Eventually.of_forall fun a ha => ?_
      have hc0 := hq0.trans_le (hcos a (hsub ha))
      exact (tendsto_timeFactor_slope.comp hx).div_const _
  -- the value of the integral
  have hval : ∫ a in (0 : ℝ)..T, (-(1 / 2) + cos a + (cos a + (1 + cos a)⁻¹) / 2) / cos a ^ 2
      = log ((R + √(R ^ 2 - r₀ ^ 2)) / r₀) + √((R - r₀) / (R + r₀)) / 2 := by
    have hpos : ∀ a ∈ uIcc 0 T, 0 < cos a ∧ 0 < 1 + cos a ∧ 0 < 1 + sin a := fun a ha => by
      rw [uIcc_of_le hT0] at ha
      have h1 := hq0.trans_le (hcos a ha)
      have h2 := sin_nonneg_of_nonneg_of_le_pi ha.1 (by linarith [pi_pos, ha.2])
      exact ⟨h1, by linarith, by linarith⟩
    set F : ℝ → ℝ := fun a => log (1 + sin a) - log (cos a) + sin a / (1 + cos a) / 2 with hF
    have hdF : ∀ a ∈ uIcc 0 T,
        HasDerivAt F ((-(1 / 2) + cos a + (cos a + (1 + cos a)⁻¹) / 2) / cos a ^ 2) a := by
      intro a ha
      obtain ⟨h1, h2, h3⟩ := hpos a ha
      refine (((((hasDerivAt_sin a).const_add 1).log h3.ne').sub
        ((hasDerivAt_cos a).log h1.ne')).add (((hasDerivAt_sin a).fun_div
          ((hasDerivAt_cos a).const_add 1) h2.ne').div_const 2)).congr_deriv ?_
      have hs : sin a ^ 2 = 1 - cos a ^ 2 := sin_sq a
      have e1 : cos a / (1 + sin a) - -sin a / cos a = 1 / cos a := by
        have := h1.ne'
        have := h3.ne'
        field_simp
        linear_combination hs
      have e2 : (cos a * (1 + cos a) - sin a * -sin a) / (1 + cos a) ^ 2
          = 1 / (1 + cos a) := by
        have := h2.ne'
        field_simp
        linear_combination hs
      rw [e1, e2]
      have := h1.ne'
      have := h2.ne'
      field_simp
      ring
    have hi : IntervalIntegrable
        (fun a => (-(1 / 2) + cos a + (cos a + (1 + cos a)⁻¹) / 2) / cos a ^ 2) volume 0 T := by
      refine ContinuousOn.intervalIntegrable ?_
      refine ((continuousOn_const.add continuousOn_cos).add
        ((continuousOn_cos.add ((continuousOn_const.add continuousOn_cos).inv₀ fun a ha =>
          (hpos a ha).2.1.ne')).div_const 2)).div (continuousOn_cos.pow 2) fun a ha =>
          pow_ne_zero 2 (hpos a ha).1.ne'
    have h0 : F 0 = 0 := by simp [hF]
    rw [integral_eq_sub_of_hasDerivAt hdF hi, h0, sub_zero]
    have hsT : sin T = √(R ^ 2 - r₀ ^ 2) / R := by
      have h1 : 1 - (r₀ / R) ^ 2 = (R ^ 2 - r₀ ^ 2) / R ^ 2 := by
        have := hR0.ne'
        field_simp
      rw [hT, sin_arccos, h1, sqrt_div (by nlinarith), sqrt_sq hR0.le]
    obtain ⟨-, -, h3⟩ := hpos T right_mem_uIcc
    have hw : 0 ≤ R ^ 2 - r₀ ^ 2 := by nlinarith
    have e1 : log (1 + sin T) - log (cos T) = log ((R + √(R ^ 2 - r₀ ^ 2)) / r₀) := by
      rw [← log_div h3.ne' (hcosT ▸ hq0).ne', hsT, hcosT]
      congr 1
      have := hR0.ne'
      have := hr₀.ne'
      field_simp
    have e2 : sin T / (1 + cos T) = √((R - r₀) / (R + r₀)) := by
      have h4 : 0 < R + r₀ := by positivity
      have h5 : √(R ^ 2 - r₀ ^ 2) / (R + r₀) = √((R - r₀) / (R + r₀)) := by
        rw [eq_comm, sqrt_eq_iff_mul_self_eq (div_nonneg (by linarith) h4.le)
          (div_nonneg (sqrt_nonneg _) h4.le), div_mul_div_comm, mul_self_sqrt hw,
          div_eq_div_iff h4.ne' (mul_pos h4 h4).ne']
        ring
      rw [hsT, hcosT, ← h5]
      have := hR0.ne'
      have := h4.ne'
      field_simp
    simp only [hF]
    rw [e1, e2]
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [hsmall] with rs h
  have h₀ : 3 * rs / 2 < r₀ := by linarith [h.1, h.2]
  rw [radarTime_sub_sqrt h.1.le h₀ hR, ← hT]
  have e : (fun a => (timeFactor (rs / r₀) (cos a) - 1) / (rs / r₀) / cos a ^ 2)
      = fun a => r₀ / rs * ((timeFactor (rs / r₀) (cos a) - 1) / cos a ^ 2) := by
    funext a
    rw [div_div_eq_mul_div]
    ring
  rw [e, intervalIntegral.integral_const_mul]
  ring

end PhysicsMath.Relativity.ClassicalTests
