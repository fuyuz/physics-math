module

public import PhysicsMath.Mathematics.SphereArchimedes
public import PhysicsMath.Mathematics.SphereMeasure
public import PhysicsMath.Mathematics.SphereThree
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Integrals of functions of the distances from two points of `ℝ³`

For two points `a`, `b` at the distance `R > 0` and `r = |x - a|`, `s = |x - b|`,
`∫ F(r, s) dx = (2π/R) ∬ F(r, s) r s dr ds` over the region `|r - s| < R < r + s`, or, in the
elliptic coordinates `u = r + s`, `v = r - s`,
`∫ F(r, s) dx = (π/(4R)) ∫_R^∞ du ∫_{-R}^R dv (u² - v²) F((u+v)/2, (u-v)/2)`.
Pure mathematics; no physical assumption is used.

## Main results
- `lintegral_two_centre`, `integral_two_centre`
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal

namespace PhysicsMath.Mathematics

/-- A function of the third component on the unit sphere. -/
private theorem lintegral_sphere_third {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ n, G (n 2) ∂sphereMeasure 3
      = ENNReal.ofReal (2 * π) * ∫⁻ z in Ioo (-1 : ℝ) 1, G z := by
  rw [lintegral_sphereMeasure_three (F := fun n => G (n 2)) (hG.comp (measurable_pi_apply 2))]
  have e : ∀ z φ : ℝ, spherePoint z φ 2 = z := fun z φ => rfl
  simp only [e]
  rw [setLIntegral_const, Real.volume_Ioo, mul_comm]
  congr 2
  ring

/-- The substitution `s = √(r² + R² - 2 r R z)`. -/
private theorem lintegral_cosine {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (G : ℝ → ℝ≥0∞) :
    ∫⁻ z in Ioo (-1 : ℝ) 1, G (√(r ^ 2 + R ^ 2 - 2 * r * R * z))
      = ∫⁻ s in Ioo |r - R| (r + R), ENNReal.ofReal (s / (r * R)) * G s := by
  set f : ℝ → ℝ := fun s => (r ^ 2 + R ^ 2 - s ^ 2) / (2 * r * R) with hf
  have hrR : 0 < 2 * r * R := by positivity
  have hpos : ∀ s ∈ Ioo |r - R| (r + R), 0 < s := fun s hs => (abs_nonneg _).trans_lt hs.1
  have hd : ∀ s ∈ Ioo |r - R| (r + R),
      HasDerivWithinAt f (-(s / (r * R))) (Ioo |r - R| (r + R)) s := by
    intro s _
    have h := (((hasDerivAt_pow 2 s).const_sub (r ^ 2 + R ^ 2)).div_const (2 * r * R))
    refine (h.congr_deriv ?_).hasDerivWithinAt
    push_cast
    field_simp
  have hinj : InjOn f (Ioo |r - R| (r + R)) := by
    intro s hs t ht h
    rw [hf, div_left_inj₀ hrR.ne'] at h
    exact (sq_eq_sq₀ (hpos s hs).le (hpos t ht).le).1 (by linear_combination -h)
  have himg : f '' Ioo |r - R| (r + R) = Ioo (-1) 1 := by
    ext z
    constructor
    · rintro ⟨s, hs, rfl⟩
      have h1 : (r - R) ^ 2 < s ^ 2 := by
        rw [← sq_abs]
        exact pow_lt_pow_left₀ hs.1 (abs_nonneg _) two_ne_zero
      have h2 : s ^ 2 < (r + R) ^ 2 := pow_lt_pow_left₀ hs.2 (hpos s hs).le two_ne_zero
      constructor
      · rw [hf, lt_div_iff₀ hrR]
        linear_combination h2
      · rw [hf, div_lt_iff₀ hrR]
        linear_combination h1
    · rintro ⟨h1, h2⟩
      have k1 : (r - R) ^ 2 < r ^ 2 + R ^ 2 - 2 * r * R * z := by
        have := mul_lt_mul_of_pos_left h2 hrR
        linear_combination this
      have k2 : r ^ 2 + R ^ 2 - 2 * r * R * z < (r + R) ^ 2 := by
        have := mul_lt_mul_of_pos_left h1 hrR
        linear_combination this
      have k0 : 0 ≤ r ^ 2 + R ^ 2 - 2 * r * R * z := (sq_nonneg _).trans k1.le
      refine ⟨√(r ^ 2 + R ^ 2 - 2 * r * R * z), ⟨?_, ?_⟩, ?_⟩
      · rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) k1
      · rw [Real.sqrt_lt' (by positivity)]
        exact k2
      · rw [hf]
        simp only [Real.sq_sqrt k0]
        field_simp
        ring
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hd hinj]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  have h0 := (hpos s hs).le
  have hsq : √(r ^ 2 + R ^ 2 - 2 * r * R * f s) = s := by
    have : r ^ 2 + R ^ 2 - 2 * r * R * f s = s ^ 2 := by
      rw [hf]
      field_simp
      ring
    rw [this, Real.sqrt_sq h0]
  rw [abs_neg, abs_of_nonneg (by positivity), hsq]

/-- The integral in polar coordinates around the first point. -/
private theorem lintegral_axis {R : ℝ} (hR : 0 < R) {F : ℝ → ℝ → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    ∫⁻ z : Space3, F (radius z) (radius (z - ![0, 0, R]))
      = ENNReal.ofReal (2 * π / R) * ∫⁻ r in Ioi (0 : ℝ), ∫⁻ s in Ioo |r - R| (r + R),
        ENNReal.ofReal (r * s) * F r s := by
  have hr : Measurable fun z : Space3 => radius z := by
    unfold radius radiusSq; fun_prop
  have hm : Measurable fun z : Space3 => F (radius z) (radius (z - ![0, 0, R])) :=
    hF.comp (hr.prodMk (hr.comp (measurable_id.sub_const _)))
  rw [lintegral_eq_lintegral_sphereMeasure hm, lintegral_lintegral_swap (by
    refine Measurable.aemeasurable ?_
    refine Measurable.mul (by fun_prop) (hm.comp ?_)
    exact measurable_snd.smul measurable_fst), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr0 : 0 < r) => ?_
  set G : ℝ → ℝ≥0∞ := fun z => F r (√(r ^ 2 + R ^ 2 - 2 * r * R * z)) with hG
  have hFr : Measurable (F r) := hF.comp measurable_prodMk_left
  have hGm : Measurable G := hFr.comp (by fun_prop)
  have e : ∀ᵐ n ∂sphereMeasure 3,
      ENNReal.ofReal (r ^ 2) * F (radius (r • n)) (radius (r • n - ![0, 0, R]))
        = ENNReal.ofReal (r ^ 2) * G (n 2) := by
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
    have hn' : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three, sq] using hn
    have h1 : radius (r • n) = r := by
      rw [radius, show radiusSq (r • n) = r ^ 2 by
        simp only [radiusSq, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
        linear_combination r ^ 2 * hn', Real.sqrt_sq hr0.le]
    have h2 : radiusSq (r • n - ![0, 0, R]) = r ^ 2 + R ^ 2 - 2 * r * R * n 2 := by
      simp only [radiusSq, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination r ^ 2 * hn'
    rw [h1, radius, h2]
  rw [lintegral_congr_ae e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_sphere_third hGm, lintegral_cosine hr0 hR (F r), ← mul_assoc,
    ← ENNReal.ofReal_mul (sq_nonneg r), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  have h0 : 0 ≤ s := (abs_nonneg _).trans hs.1.le
  rw [← mul_assoc (ENNReal.ofReal (2 * π / R)),
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * π / R),
    ← mul_assoc (ENNReal.ofReal (r ^ 2 * (2 * π))),
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ r ^ 2 * (2 * π))]
  refine congrArg (fun t => ENNReal.ofReal t * F r s) ?_
  field_simp

/-- The change to the elliptic coordinates `u = r + s`, `v = r - s`. -/
private theorem lintegral_elliptic {R : ℝ} {H : ℝ → ℝ → ℝ≥0∞}
    (hH : Measurable (Function.uncurry H)) :
    ∫⁻ r in Ioi (0 : ℝ), ∫⁻ s in Ioo |r - R| (r + R), H r s
      = ENNReal.ofReal (1 / 2) * ∫⁻ u in Ioi R, ∫⁻ v in Ioo (-R) R,
        H ((u + v) / 2) ((u - v) / 2) := by
  have hH' : ∀ {f g : ℝ × ℝ → ℝ}, Measurable f → Measurable g →
      Measurable fun p => H (f p) (g p) := fun hf hg => hH.comp (hf.prodMk hg)
  set S : Set (ℝ × ℝ) := {p | (R + p.2) / 2 < p.1} with hS
  have hSm : MeasurableSet S := measurableSet_lt (by fun_prop) measurable_fst
  set K : ℝ → ℝ → ℝ≥0∞ := fun r v => S.indicator (fun p => H p.1 (p.1 - p.2)) (r, v) with hK
  have hKm : Measurable (Function.uncurry K) :=
    (hH' measurable_fst (measurable_fst.sub measurable_snd)).indicator hSm
  have step1 : ∀ r ∈ Ioi (0 : ℝ),
      ∫⁻ s in Ioo |r - R| (r + R), H r s = ∫⁻ v in Ioo (-R) R, K r v := by
    intro r _
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
      ← lintegral_sub_left_eq_self _ r]
    refine lintegral_congr fun v => ?_
    have hiff : r - v ∈ Ioo |r - R| (r + R) ↔ v ∈ Ioo (-R) R ∧ (R + v) / 2 < r := by
      simp only [mem_Ioo, abs_sub_lt_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    by_cases h : v ∈ Ioo (-R) R
    · rw [indicator_of_mem h]
      by_cases h' : (R + v) / 2 < r
      · simp only [hK]
        rw [indicator_of_mem (hiff.2 ⟨h, h'⟩), indicator_of_mem (show (r, v) ∈ S from h')]
      · simp only [hK]
        rw [indicator_of_notMem fun k => h' (hiff.1 k).2,
          indicator_of_notMem (show (r, v) ∉ S from h')]
    · rw [indicator_of_notMem h, indicator_of_notMem fun k => h (hiff.1 k).1]
  have step2 : ∀ v ∈ Ioo (-R) R, ∫⁻ r in Ioi (0 : ℝ), K r v
      = ENNReal.ofReal (1 / 2) * ∫⁻ u in Ioi R, H ((u + v) / 2) ((u - v) / 2) := by
    intro v hv
    have h0 : 0 ≤ (R + v) / 2 := by linarith [hv.1]
    have e : ∀ r, K r v = (Ioi ((R + v) / 2)).indicator (fun r => H r (r - v)) r := fun r => by
      simp only [hK, hS, indicator_apply, mem_ofPred_eq, mem_Ioi]
    have himg : (fun u => (u + v) / 2) '' Ioi R = Ioi ((R + v) / 2) := by
      ext r
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hu' : R < u := hu
        exact show (R + v) / 2 < (u + v) / 2 by linarith
      · intro hr
        have hr' : (R + v) / 2 < r := hr
        exact ⟨2 * r - v, show R < 2 * r - v by linarith, by ring⟩
    simp only [e]
    rw [setLIntegral_indicator measurableSet_Ioi,
      inter_eq_left.2 (Ioi_subset_Ioi h0), ← himg,
      lintegral_image_eq_lintegral_abs_deriv_mul (f := fun u => (u + v) / 2)
        (f' := fun _ => 1 / 2) measurableSet_Ioi
        (fun u _ => (((hasDerivAt_id u).add_const v).div_const 2).hasDerivWithinAt)
        (fun u _ w _ h => by simpa using h),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 2
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi step1,
    lintegral_lintegral_swap hKm.aemeasurable,
    setLIntegral_congr_fun measurableSet_Ioo step2,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap (by
      refine Measurable.aemeasurable ?_
      exact hH' (by fun_prop) (by fun_prop))]

/-- **The two-centre integral** of a nonnegative function of the distances from two points, in
elliptic coordinates. -/
theorem lintegral_two_centre {a b : EuclideanSpace ℝ (Fin 3)} (hab : a ≠ b)
    {F : ℝ → ℝ → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    ∫⁻ x, F ‖x - a‖ ‖x - b‖
      = ENNReal.ofReal (π / (4 * ‖b - a‖)) * ∫⁻ u in Ioi ‖b - a‖,
        ∫⁻ v in Ioo (-‖b - a‖) ‖b - a‖,
          ENNReal.ofReal (u ^ 2 - v ^ 2) * F ((u + v) / 2) ((u - v) / 2) := by
  set R := ‖b - a‖ with hRdef
  have hR : 0 < R := norm_pos_iff.2 (sub_ne_zero.2 hab.symm)
  have hr : Measurable fun z : Space3 => radius z := by
    unfold radius radiusSq; fun_prop
  have h1 : ∫⁻ x, F ‖x - a‖ ‖x - b‖ = ∫⁻ z : Space3, F (radius z) (radius (z - ![0, 0, R])) := by
    obtain ⟨L, hL⟩ := exists_isometryMap_eq_axis (WithLp.ofLp (b - a))
    have hrad : radius (WithLp.ofLp (b - a)) = R := by
      rw [radius_eq_norm, WithLp.toLp_ofLp]
    rw [hrad] at hL
    have hm : Measurable fun z : Space3 => F (radius z) (radius (z - ![0, 0, R])) :=
      hF.comp (hr.prodMk (hr.comp (measurable_id.sub_const _)))
    have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 3) =>
        isometryMap L (WithLp.ofLp (x - a))) volume volume :=
      (measurePreserving_isometryMap L).comp
        (measurePreserving_ofLp_three.comp (measurePreserving_sub_right volume a))
    rw [← hmp.lintegral_comp hm]
    refine lintegral_congr fun x => ?_
    have e1 : radius (isometryMap L (WithLp.ofLp (x - a))) = ‖x - a‖ := by
      rw [radius_isometryMap, radius_eq_norm, WithLp.toLp_ofLp]
    have e2 : radius (isometryMap L (WithLp.ofLp (x - a)) - ![0, 0, R]) = ‖x - b‖ := by
      rw [← hL, ← isometryMap_sub, radius_isometryMap, radius_eq_norm, WithLp.toLp_sub,
        WithLp.toLp_ofLp, WithLp.toLp_ofLp, sub_sub_sub_cancel_right]
    rw [e1, e2]
  have hH : Measurable (Function.uncurry fun r s => ENNReal.ofReal (r * s) * F r s) :=
    (measurable_fst.mul measurable_snd).ennreal_ofReal.mul hF
  rw [h1, lintegral_axis hR hF, lintegral_elliptic hH, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  have e : ∀ u ∈ Ioi R, ∫⁻ v in Ioo (-R) R,
      ENNReal.ofReal ((u + v) / 2 * ((u - v) / 2)) * F ((u + v) / 2) ((u - v) / 2)
        = ENNReal.ofReal (1 / 4) * ∫⁻ v in Ioo (-R) R,
          ENNReal.ofReal (u ^ 2 - v ^ 2) * F ((u + v) / 2) ((u - v) / 2) := by
    intro u _
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun v => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
    congr 2
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi e,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp

/-- **The two-centre integral** `∫ F(|x-a|, |x-b|) dx
= (π/(4R)) ∫_R^∞ du ∫_{-R}^R dv (u² - v²) F((u+v)/2, (u-v)/2)`, `R = |b - a|`, for a nonnegative
function for which the right side exists. -/
theorem integral_two_centre {a b : EuclideanSpace ℝ (Fin 3)} (hab : a ≠ b) {F : ℝ → ℝ → ℝ}
    (hF : Measurable (Function.uncurry F))
    (h0 : ∀ r s, |r - s| ≤ ‖b - a‖ → ‖b - a‖ ≤ r + s → 0 ≤ F r s)
    (hint : IntegrableOn (fun p : ℝ × ℝ => (p.1 ^ 2 - p.2 ^ 2)
      * F ((p.1 + p.2) / 2) ((p.1 - p.2) / 2)) (Ioi ‖b - a‖ ×ˢ Ioo (-‖b - a‖) ‖b - a‖)) :
    Integrable (fun x => F ‖x - a‖ ‖x - b‖) ∧
      ∫ x, F ‖x - a‖ ‖x - b‖
        = π / (4 * ‖b - a‖) * ∫ u in Ioi ‖b - a‖, ∫ v in Ioo (-‖b - a‖) ‖b - a‖,
          (u ^ 2 - v ^ 2) * F ((u + v) / 2) ((u - v) / 2) := by
  set R := ‖b - a‖ with hRdef
  have hR : 0 < R := norm_pos_iff.2 (sub_ne_zero.2 hab.symm)
  set G : ℝ × ℝ → ℝ := fun p => (p.1 ^ 2 - p.2 ^ 2)
    * F ((p.1 + p.2) / 2) ((p.1 - p.2) / 2) with hG
  have hG0 : ∀ u ∈ Ioi R, ∀ v ∈ Ioo (-R) R,
      0 ≤ u ^ 2 - v ^ 2 ∧ 0 ≤ F ((u + v) / 2) ((u - v) / 2) := by
    intro u (hu : R < u) v hv
    have hv' : |v| ≤ R := abs_le.2 ⟨hv.1.le, hv.2.le⟩
    refine ⟨sub_nonneg.2 (sq_le_sq.2 ?_), h0 _ _ ?_ ?_⟩
    · rw [abs_of_pos (hR.trans hu)]
      exact hv'.trans hu.le
    · rwa [show (u + v) / 2 - (u - v) / 2 = v by ring]
    · rw [show (u + v) / 2 + (u - v) / 2 = u by ring]
      exact hu.le
  have hG0' : 0 ≤ᵐ[volume.restrict (Ioi R ×ˢ Ioo (-R) R)] G :=
    (ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioo)).2
      (Filter.Eventually.of_forall fun p hp =>
        mul_nonneg (hG0 _ hp.1 _ hp.2).1 (hG0 _ hp.1 _ hp.2).2)
  have hGm : Measurable G := by
    have : Measurable fun p : ℝ × ℝ => F ((p.1 + p.2) / 2) ((p.1 - p.2) / 2) :=
      hF.comp ((by fun_prop : Measurable fun p : ℝ × ℝ => (p.1 + p.2) / 2).prodMk (by fun_prop))
    exact ((measurable_fst.pow_const 2).sub (measurable_snd.pow_const 2)).mul this
  have hrhs : ∫⁻ u in Ioi R, ∫⁻ v in Ioo (-R) R,
      ENNReal.ofReal (u ^ 2 - v ^ 2) * ENNReal.ofReal (F ((u + v) / 2) ((u - v) / 2))
        = ENNReal.ofReal (∫ p in Ioi R ×ˢ Ioo (-R) R, G p) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint hG0', Measure.volume_eq_prod,
      ← Measure.prod_restrict, lintegral_prod _ hGm.ennreal_ofReal.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    refine setLIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
    exact (ENNReal.ofReal_mul (hG0 u hu v hv).1).symm
  have hF' : Measurable (Function.uncurry fun r s => ENNReal.ofReal (F r s)) :=
    hF.ennreal_ofReal
  have hl := lintegral_two_centre hab hF'
  rw [← hRdef, hrhs, ← ENNReal.ofReal_mul (by positivity)] at hl
  have hfm : AEStronglyMeasurable (fun x => F ‖x - a‖ ‖x - b‖) volume :=
    (hF.comp ((by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin 3) => ‖x - a‖).prodMk
      (by fun_prop))).aestronglyMeasurable
  have hf0 : ∀ x, 0 ≤ F ‖x - a‖ ‖x - b‖ := by
    intro x
    have e : (x - a) - (x - b) = b - a := by abel
    refine h0 _ _ ?_ ?_
    · have := abs_norm_sub_norm_le (x - a) (x - b)
      rwa [e] at this
    · have := norm_sub_le (x - a) (x - b)
      rwa [e] at this
  have hfi : Integrable fun x => F ‖x - a‖ ‖x - b‖ := by
    refine ⟨hfm, (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf0)).2 ?_⟩
    rw [hl]
    exact ENNReal.ofReal_lt_top
  refine ⟨hfi, ?_⟩
  have hI : ∫ p in Ioi R ×ˢ Ioo (-R) R, G p
      = ∫ u in Ioi R, ∫ v in Ioo (-R) R, G (u, v) := by
    rw [Measure.volume_eq_prod, setIntegral_prod G (by rwa [← Measure.volume_eq_prod])]
  have hnn : 0 ≤ ∫ p in Ioi R ×ˢ Ioo (-R) R, G p := integral_nonneg_of_ae hG0'
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf0) hfm, hl,
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) hnn), hI]

end PhysicsMath.Mathematics
