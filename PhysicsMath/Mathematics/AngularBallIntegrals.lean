module

public import PhysicsMath.Mathematics.ThreeMomentumPhaseSpace

/-!
# Integrals over `ℝ³` of functions of the radius and of the angle with an axis

`∫ F(|q|, cos θ) d³q = 2π ∫₀^∞ r² ∫_{-1}^{1} F(r, z) dz dr`, where `θ` is the angle between `q`
and a fixed unit vector. Pure mathematics; no physical assumption is used.

## Main results
- `lintegral_norm_angle`: the formula for nonnegative functions
- `integrableOn_closedBall_angle`, `setIntegral_closedBall_angle`: the formula over a ball, for
  `F` with `r² |F(r, z)|` bounded
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open MeasureTheory Set Real Metric
open scoped ENNReal RealInnerProductSpace

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- **Height and radius**: the integral of a function of `|q|` and of the cosine of the angle
between `q` and the unit vector `u`. -/
theorem lintegral_norm_angle {F : ℝ → ℝ → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) {u : V}
    (hu : ‖u‖ = 1) :
    ∫⁻ q : V, F ‖q‖ (⟪u, q⟫ / ‖q‖)
      = ENNReal.ofReal (2 * π) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2)
        * ∫⁻ z in Ioo (-1 : ℝ) 1, F r z := by
  set g : ℝ → ℝ → ℝ≥0∞ := fun r d => F r ((d ^ 2 - 1 - r ^ 2) / (2 * r)) with hg
  have hm : Measurable fun x : ℝ × ℝ => (x.2 ^ 2 - 1 - x.1 ^ 2) / (2 * x.1) := by fun_prop
  have hgm : Measurable (Function.uncurry g) := hF.comp (measurable_fst.prodMk hm)
  have h1 : ∀ q : V, F ‖q‖ (⟪u, q⟫ / ‖q‖) = g ‖q‖ ‖u + q‖ := by
    intro q
    rcases eq_or_ne q 0 with h0 | h0
    · simp [hg, h0, hu]
    have hr : ‖q‖ ≠ 0 := norm_ne_zero_iff.2 h0
    simp only [hg, norm_add_sq_real, hu]
    congr 1
    field_simp
    ring
  rw [lintegral_congr h1, lintegral_norm_norm_add hgm u, hu]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
  have h2 : 0 ≤ 1 ^ 2 + r ^ 2 + 2 * 1 * r * z := by
    nlinarith [mul_nonneg hr.le (show 0 ≤ 1 + z by linarith [hz.1]), sq_nonneg (r - 1)]
  simp only [hg, thirdSide, sq_sqrt h2]
  congr 1
  field_simp
  ring

/-- The formula over a ball, for a nonnegative function with `r² F(r, z) ≤ C`. -/
private theorem nonneg_closedBall_angle {F : ℝ → ℝ → ℝ} (hF : Measurable (Function.uncurry F))
    {u : V} (hu : ‖u‖ = 1) {C R : ℝ} (hR : 0 ≤ R) (h0 : ∀ r z, 0 ≤ F r z)
    (hC : ∀ r z, 0 < r → z ∈ Icc (-1 : ℝ) 1 → r ^ 2 * F r z ≤ C) :
    IntegrableOn (fun q : V => F ‖q‖ (⟪u, q⟫ / ‖q‖)) (closedBall 0 R) ∧
      IntervalIntegrable (fun r => r ^ 2 * ∫ z in (-1 : ℝ)..1, F r z) volume 0 R ∧
      ∫ q in closedBall (0 : V) R, F ‖q‖ (⟪u, q⟫ / ‖q‖)
        = 2 * π * ∫ r in (0 : ℝ)..R, r ^ 2 * ∫ z in (-1 : ℝ)..1, F r z := by
  have hC0 : 0 ≤ C := by
    have := hC 1 0 one_pos (by norm_num)
    exact (mul_nonneg (sq_nonneg _) (h0 _ _)).trans this
  have hsec : ∀ r, 0 < r → IntegrableOn (F r) (Ioo (-1 : ℝ) 1) := by
    intro r hr
    refine Measure.integrableOn_of_bounded (M := C / r ^ 2) measure_Ioo_lt_top.ne
      (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    rw [Real.norm_of_nonneg (h0 _ _), le_div_iff₀' (pow_pos hr 2)]
    exact hC r z hr (Ioo_subset_Icc_self hz)
  set G : ℝ → ℝ := fun r => r ^ 2 * ∫ z in Ioo (-1 : ℝ) 1, F r z with hG
  have hGeq : G = fun r => r ^ 2 * ∫ z in (-1 : ℝ)..1, F r z := by
    funext r
    rw [hG, intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
  have hGm : Measurable G := by
    have : StronglyMeasurable fun r => ∫ z in Ioo (-1 : ℝ) 1, F r z :=
      StronglyMeasurable.integral_prod_right' hF.stronglyMeasurable
    exact (measurable_id.pow_const 2).mul this.measurable
  have hG0 : ∀ r, 0 ≤ G r := fun r =>
    mul_nonneg (sq_nonneg _) (integral_nonneg fun z => h0 _ _)
  have hGb : ∀ r, 0 < r → G r ≤ 2 * C := by
    intro r hr
    have h1 : G r = ∫ z in Ioo (-1 : ℝ) 1, r ^ 2 * F r z := (integral_const_mul _ _).symm
    have h2 : ∫ z in Ioo (-1 : ℝ) 1, r ^ 2 * F r z ≤ ∫ _ in Ioo (-1 : ℝ) 1, C :=
      setIntegral_mono_on ((hsec r hr).const_mul _)
        (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo
        fun z hz => hC r z hr (Ioo_subset_Icc_self hz)
    rw [h1]
    refine h2.trans_eq ?_
    rw [setIntegral_const, Real.volume_real_Ioo_of_le (by norm_num), smul_eq_mul]
    ring
  have hGi : IntegrableOn G (Ioc 0 R) := by
    refine Measure.integrableOn_of_bounded (M := 2 * C) measure_Ioc_lt_top.ne
      hGm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_of_nonneg (hG0 r)]
    exact hGb r hr.1
  set H : ℝ → ℝ → ℝ≥0∞ := fun r z => (Iic R).indicator (fun r => ENNReal.ofReal (F r z)) r
    with hH
  have hHm : Measurable (Function.uncurry H) := by
    have : Function.uncurry H = (Prod.fst ⁻¹' Iic R).indicator
        fun x => ENNReal.ofReal (Function.uncurry F x) := by
      funext x
      rfl
    rw [this]
    exact hF.ennreal_ofReal.indicator (measurable_fst measurableSet_Iic)
  have hlin : ∫⁻ q in closedBall (0 : V) R, ENNReal.ofReal (F ‖q‖ (⟪u, q⟫ / ‖q‖))
      = ENNReal.ofReal (2 * π * ∫ r in Ioc 0 R, G r) := by
    have h1 : ∫⁻ q in closedBall (0 : V) R, ENNReal.ofReal (F ‖q‖ (⟪u, q⟫ / ‖q‖))
        = ∫⁻ q : V, H ‖q‖ (⟪u, q⟫ / ‖q‖) := by
      rw [← lintegral_indicator measurableSet_closedBall]
      refine lintegral_congr fun q => ?_
      by_cases hq : ‖q‖ ≤ R
      · rw [indicator_of_mem (mem_closedBall_zero_iff.2 hq), hH]
        exact (indicator_of_mem (mem_Iic.2 hq) (fun r => ENNReal.ofReal (F r _))).symm
      · rw [indicator_of_notMem (mt mem_closedBall_zero_iff.1 hq), hH]
        exact (indicator_of_notMem (mt mem_Iic.1 hq) (fun r => ENNReal.ofReal (F r _))).symm
    have h2 : ∀ r ∈ Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * ∫⁻ z in Ioo (-1 : ℝ) 1, H r z
        = (Iic R).indicator (fun r => ENNReal.ofReal (G r)) r := by
      intro r hr
      by_cases hrR : r ∈ Iic R
      · have h3 : ∀ z, H r z = ENNReal.ofReal (F r z) := fun z =>
          indicator_of_mem hrR (fun r => ENNReal.ofReal (F r z))
        rw [indicator_of_mem hrR, lintegral_congr h3,
          ← ofReal_integral_eq_lintegral_ofReal (hsec r hr) (ae_of_all _ fun z => h0 _ _),
          ← ENNReal.ofReal_mul (sq_nonneg _)]
      · have h3 : ∀ z, H r z = 0 := fun z =>
          indicator_of_notMem hrR (fun r => ENNReal.ofReal (F r z))
        rw [indicator_of_notMem hrR, lintegral_congr h3, lintegral_zero, mul_zero]
    rw [h1, lintegral_norm_angle hHm hu, setLIntegral_congr_fun measurableSet_Ioi h2,
      setLIntegral_indicator measurableSet_Iic, inter_comm, Ioi_inter_Iic,
      ← ofReal_integral_eq_lintegral_ofReal hGi (ae_of_all _ hG0),
      ← ENNReal.ofReal_mul (by positivity)]
  have hm : Measurable fun q : V => F ‖q‖ (⟪u, q⟫ / ‖q‖) :=
    hF.comp (measurable_norm.prodMk
      ((Continuous.measurable (by fun_prop)).div measurable_norm))
  have hi : IntegrableOn (fun q : V => F ‖q‖ (⟪u, q⟫ / ‖q‖)) (closedBall 0 R) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun q => h0 _ _), hlin]
    exact ENNReal.ofReal_lt_top
  refine ⟨hi, ?_, ?_⟩
  · rw [← hGeq, intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
    exact hGi
  · have h1 : (fun r => r ^ 2 * ∫ z in (-1 : ℝ)..1, F r z) = G := hGeq.symm
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun q => h0 _ _) hm.aestronglyMeasurable,
      hlin, ENNReal.toReal_ofReal (mul_nonneg (by positivity) (integral_nonneg hG0)), h1,
      intervalIntegral.integral_of_le hR]

variable {F : ℝ → ℝ → ℝ} {u : V} {C R : ℝ}

/-- **The integral over a ball** of a function of the radius and of the angle, for `r² |F|`
bounded: the function is integrable, the radial integral exists, and
`∫ F = 2π ∫₀^R r² ∫_{-1}^{1} F(r, z) dz dr`. -/
theorem closedBall_angle (hF : Measurable (Function.uncurry F)) (hu : ‖u‖ = 1) (hR : 0 ≤ R)
    (hC : ∀ r z, 0 < r → z ∈ Icc (-1 : ℝ) 1 → r ^ 2 * |F r z| ≤ C) :
    IntegrableOn (fun q : V => F ‖q‖ (⟪u, q⟫ / ‖q‖)) (closedBall 0 R) ∧
      IntervalIntegrable (fun r => r ^ 2 * ∫ z in (-1 : ℝ)..1, F r z) volume 0 R ∧
      ∫ q in closedBall (0 : V) R, F ‖q‖ (⟪u, q⟫ / ‖q‖)
        = 2 * π * ∫ r in (0 : ℝ)..R, r ^ 2 * ∫ z in (-1 : ℝ)..1, F r z := by
  have hp := nonneg_closedBall_angle (F := fun r z => max (F r z) 0) (C := C)
    (Measurable.max hF measurable_const) hu hR (fun r z => le_max_right _ _) fun r z hr hz =>
      (mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) (sq_nonneg _)).trans
        (hC r z hr hz)
  have hn := nonneg_closedBall_angle (F := fun r z => max (-F r z) 0) (C := C)
    (Measurable.max hF.neg measurable_const) hu hR (fun r z => le_max_right _ _) fun r z hr hz =>
      (mul_le_mul_of_nonneg_left (max_le (neg_le_abs _) (abs_nonneg _)) (sq_nonneg _)).trans
        (hC r z hr hz)
  have hsplit : ∀ a : ℝ, max a 0 - max (-a) 0 = a := fun a => by
    rcases le_total a 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_sub, neg_neg]
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]
  have hsec : ∀ r, 0 < r → ∀ G : ℝ → ℝ → ℝ, Measurable (Function.uncurry G) →
      (∀ z, |G r z| ≤ |F r z|) → IntervalIntegrable (G r) volume (-1) 1 := by
    intro r hr G hG hle
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    refine Measure.integrableOn_of_bounded (M := C / r ^ 2) measure_Ioc_lt_top.ne
      (hG.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    rw [Real.norm_eq_abs, le_div_iff₀' (pow_pos hr 2)]
    exact (mul_le_mul_of_nonneg_left (hle z) (sq_nonneg _)).trans
      (hC r z hr (Ioc_subset_Icc_self hz))
  have hfun : (fun q : V => F ‖q‖ (⟪u, q⟫ / ‖q‖))
      = fun q => max (F ‖q‖ (⟪u, q⟫ / ‖q‖)) 0 - max (-F ‖q‖ (⟪u, q⟫ / ‖q‖)) 0 :=
    funext fun q => (hsplit _).symm
  have hrad : ∀ᵐ r : ℝ, r ∈ uIoc (0 : ℝ) R →
      r ^ 2 * ∫ z in (-1 : ℝ)..1, F r z
        = r ^ 2 * (∫ z in (-1 : ℝ)..1, max (F r z) 0)
          - r ^ 2 * ∫ z in (-1 : ℝ)..1, max (-F r z) 0 := by
    refine ae_of_all _ fun r hr => ?_
    rw [uIoc_of_le hR] at hr
    have h1 := hsec r hr.1 (fun r z => max (F r z) 0) (Measurable.max hF measurable_const)
      fun z => by
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le (le_abs_self _) (abs_nonneg _)
    have h2 := hsec r hr.1 (fun r z => max (-F r z) 0) (Measurable.max hF.neg measurable_const)
      fun z => by
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le (neg_le_abs _) (abs_nonneg _)
    rw [← mul_sub, ← intervalIntegral.integral_sub h1 h2]
    simp only [hsplit]
  refine ⟨?_, ?_, ?_⟩
  · rw [hfun]
    exact hp.1.sub hn.1
  · exact (hp.2.1.sub hn.2.1).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).2 (hrad.mono fun r h hr => (h hr).symm))
  · rw [hfun, integral_sub hp.1 hn.1, hp.2.2, hn.2.2, ← mul_sub,
      ← intervalIntegral.integral_sub hp.2.1 hn.2.1]
    congr 1
    exact (intervalIntegral.integral_congr_ae hrad).symm

end PhysicsMath.Mathematics
