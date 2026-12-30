module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.Mathematics.AngularBallIntegrals
public import PhysicsMath.Mathematics.YukawaFourier

/-!
# The Coulomb potential of an exponential density

For `μ > 0` and `x ≠ 0` in three dimensions,

`∫ e^{-μ|y|}/|x - y| d³y = 4π (2/(μ³|x|) - e^{-μ|x|} (1/μ² + 2/(μ³|x|)))`.

Pure mathematics; no physical assumption is used.

## Main results
- `integrable_exp_div_dist`, `integral_exp_div_dist`
- `integral_exp_neg_div_norm`: `∫ e^{-μ|y|}/|y| d³y = 4π/μ²`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open MeasureTheory Set Filter intervalIntegral
open scoped Real Topology ENNReal InnerProductSpace

/-- Space. -/
local notation "E₃" => EuclideanSpace ℝ (Fin 3)

/-- `∫ e^{-μ|y|}/|y| d³y = 4π/μ²`. -/
theorem integral_exp_neg_div_norm {μ : ℝ} (hμ : 0 < μ) :
    ∫ y : E₃, Real.exp (-(μ * ‖y‖)) / ‖y‖ = 4 * π / μ ^ 2 := by
  have h := integral_cexp_inner_mul_exp_neg_div_norm hμ (0 : E₃)
  simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul,
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_complex_ofReal] at h
  rw [zero_add] at h
  exact_mod_cast h

/-- `∫_{-1}^{1} dz/√(r² + ρ² - 2rρz) = 2/max(r, ρ)`. -/
private theorem integral_inv_sqrt_angle {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (h : r ≠ ρ) :
    ∫ z in (-1 : ℝ)..1, (√(r ^ 2 + ρ ^ 2 - 2 * r * ρ * z))⁻¹ = 2 / max r ρ := by
  have pos : ∀ z ∈ uIcc (-1 : ℝ) 1, 0 < r ^ 2 + ρ ^ 2 - 2 * r * ρ * z := by
    intro z hz
    rw [uIcc_of_le (by norm_num)] at hz
    have h1 : 0 < (r - ρ) ^ 2 := pow_two_pos_of_ne_zero (sub_ne_zero.2 h)
    nlinarith [mul_nonneg (mul_nonneg hr.le hρ.le) (sub_nonneg.2 hz.2)]
  have hd : ∀ z ∈ uIcc (-1 : ℝ) 1, HasDerivAt
      (fun z => -√(r ^ 2 + ρ ^ 2 - 2 * r * ρ * z) / (r * ρ))
      (√(r ^ 2 + ρ ^ 2 - 2 * r * ρ * z))⁻¹ z := by
    intro z hz
    have d := (((hasDerivAt_id z).const_mul (2 * r * ρ)).const_sub (r ^ 2 + ρ ^ 2)).sqrt
      (pos z hz).ne'
    refine (d.neg.div_const (r * ρ)).congr_deriv ?_
    have := (Real.sqrt_pos.2 (pos z hz)).ne'
    simp only [id]
    field_simp
  have cont : ContinuousOn (fun z => (√(r ^ 2 + ρ ^ 2 - 2 * r * ρ * z))⁻¹) (uIcc (-1) 1) :=
    ContinuousOn.inv₀ (by fun_prop) fun z hz => (Real.sqrt_pos.2 (pos z hz)).ne'
  rw [integral_eq_sub_of_hasDerivAt hd cont.intervalIntegrable]
  have e1 : r ^ 2 + ρ ^ 2 - 2 * r * ρ * 1 = (r - ρ) ^ 2 := by ring
  have e2 : r ^ 2 + ρ ^ 2 - 2 * r * ρ * -1 = (r + ρ) ^ 2 := by ring
  rw [e1, e2, Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity : 0 ≤ r + ρ)]
  rcases le_total r ρ with hle | hle
  · rw [max_eq_right hle, abs_of_nonpos (by linarith)]
    field_simp
    ring
  · rw [max_eq_left hle, abs_of_nonneg (by linarith)]
    field_simp
    ring

private theorem hasDerivAt_exp_neg_mul (μ ρ : ℝ) :
    HasDerivAt (fun ρ => Real.exp (-(μ * ρ))) (-μ * Real.exp (-(μ * ρ))) ρ := by
  refine (((hasDerivAt_id ρ).const_mul μ).neg).exp.congr_deriv ?_
  simp only [Pi.neg_apply, id]
  ring

/-- The radial integral inside the radius `r`. -/
private theorem integral_Ioc_sq_mul_exp_neg_div {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r) :
    ∫ ρ in Ioc (0 : ℝ) r, ρ ^ 2 * Real.exp (-(μ * ρ)) / r
      = (2 / μ ^ 3 - Real.exp (-(μ * r)) * (r ^ 2 / μ + 2 * r / μ ^ 2 + 2 / μ ^ 3)) / r := by
  have μ0 := hμ.ne'
  set A : ℝ → ℝ := fun ρ => -Real.exp (-(μ * ρ)) * (ρ ^ 2 / μ + 2 * ρ / μ ^ 2 + 2 / μ ^ 3) / r
    with hA
  have dA : ∀ ρ : ℝ, HasDerivAt A (ρ ^ 2 * Real.exp (-(μ * ρ)) / r) ρ := by
    intro ρ
    have p := (((hasDerivAt_pow 2 ρ).div_const μ).add
      (((hasDerivAt_id ρ).const_mul 2).div_const (μ ^ 2))).add_const (2 / μ ^ 3)
    refine (((hasDerivAt_exp_neg_mul μ ρ).neg.mul p).div_const r).congr_deriv ?_
    simp only [Pi.neg_apply, Pi.add_apply, id]
    push_cast
    field_simp
    ring
  have cA : Continuous fun ρ : ℝ => ρ ^ 2 * Real.exp (-(μ * ρ)) / r := by fun_prop
  rw [← intervalIntegral.integral_of_le hr.le,
    integral_eq_sub_of_hasDerivAt (fun ρ _ => dA ρ) (cA.intervalIntegrable _ _)]
  simp only [hA, mul_zero, neg_zero, Real.exp_zero]
  ring

/-- The radial integral outside the radius `r`. -/
private theorem integral_Ioi_mul_exp_neg {μ r : ℝ} (hμ : 0 < μ) (hr : 0 ≤ r) :
    IntegrableOn (fun ρ : ℝ => ρ * Real.exp (-(μ * ρ))) (Ioi r) ∧
      ∫ ρ in Ioi r, ρ * Real.exp (-(μ * ρ)) = Real.exp (-(μ * r)) * (r / μ + 1 / μ ^ 2) := by
  have μ0 := hμ.ne'
  set B : ℝ → ℝ := fun ρ => -Real.exp (-(μ * ρ)) * (ρ / μ + 1 / μ ^ 2) with hB
  have dB : ∀ ρ : ℝ, HasDerivAt B (ρ * Real.exp (-(μ * ρ))) ρ := by
    intro ρ
    have p := ((hasDerivAt_id ρ).div_const μ).add_const (1 / μ ^ 2)
    refine ((hasDerivAt_exp_neg_mul μ ρ).neg.mul p).congr_deriv ?_
    simp only [Pi.neg_apply, id]
    field_simp
    ring
  have intB : IntegrableOn (fun ρ : ℝ => ρ * Real.exp (-(μ * ρ))) (Ioi r) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := μ) (by norm_num)
      one_pos hμ
    refine (h.mono_set (Ioi_subset_Ioi hr)).congr_fun (fun ρ _ => ?_) measurableSet_Ioi
    simp only [Real.rpow_one, neg_mul]
  have limB : Tendsto B atTop (𝓝 0) := by
    have h1 : Tendsto (fun ρ : ℝ => ρ * Real.exp (-(μ * ρ))) atTop (𝓝 0) := by
      have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 μ hμ
      refine h.congr fun ρ => ?_
      rw [Real.rpow_one, neg_mul]
    have h2 : Tendsto (fun ρ : ℝ => Real.exp (-(μ * ρ))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hμ)
    have h := ((h1.div_const μ).add (h2.div_const (μ ^ 2))).neg
    rw [zero_div, zero_div, add_zero, neg_zero] at h
    refine h.congr fun ρ => ?_
    rw [hB]
    ring
  refine ⟨intB, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun ρ _ => dB ρ) intB limB, hB]
  ring

/-- The two radial integrals. -/
private theorem lintegral_radial_max {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r) :
    ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ 2 * Real.exp (-(μ * ρ)) / max r ρ)
      = ENNReal.ofReal (2 / (μ ^ 3 * r) - Real.exp (-(μ * r))
        * (1 / μ ^ 2 + 2 / (μ ^ 3 * r))) := by
  have μ0 := hμ.ne'
  have r0 := hr.ne'
  have cA : Continuous fun ρ : ℝ => ρ ^ 2 * Real.exp (-(μ * ρ)) / r := by fun_prop
  have inner := integral_Ioc_sq_mul_exp_neg_div hμ hr
  obtain ⟨intB, outer⟩ := integral_Ioi_mul_exp_neg hμ hr.le
  have e1 : ∀ ρ ∈ Ioc (0 : ℝ) r, ρ ^ 2 * Real.exp (-(μ * ρ)) / max r ρ
      = ρ ^ 2 * Real.exp (-(μ * ρ)) / r := fun ρ hρ => by rw [max_eq_left hρ.2]
  have e2 : ∀ ρ ∈ Ioi r, ρ ^ 2 * Real.exp (-(μ * ρ)) / max r ρ = ρ * Real.exp (-(μ * ρ)) := by
    intro ρ (hρ : r < ρ)
    have := (hr.trans hρ).ne'
    rw [max_eq_right hρ.le]
    field_simp
  have i1 : IntegrableOn (fun ρ => ρ ^ 2 * Real.exp (-(μ * ρ)) / max r ρ) (Ioc 0 r) :=
    (cA.integrableOn_Ioc).congr_fun (fun ρ hρ => (e1 ρ hρ).symm) measurableSet_Ioc
  have i2 : IntegrableOn (fun ρ => ρ ^ 2 * Real.exp (-(μ * ρ)) / max r ρ) (Ioi r) :=
    intB.congr_fun (fun ρ hρ => (e2 ρ hρ).symm) measurableSet_Ioi
  have int : IntegrableOn (fun ρ => ρ ^ 2 * Real.exp (-(μ * ρ)) / max r ρ) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hr.le]
    exact i1.union i2
  have nn : ∀ ρ : ℝ, 0 ≤ ρ ^ 2 * Real.exp (-(μ * ρ)) / max r ρ := fun ρ =>
    div_nonneg (by positivity) (hr.le.trans (le_max_left _ _))
  rw [← ofReal_integral_eq_lintegral_ofReal int (ae_of_all _ nn), ← Ioc_union_Ioi_eq_Ioi hr.le,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi i1 i2,
    setIntegral_congr_fun measurableSet_Ioc e1, setIntegral_congr_fun measurableSet_Ioi e2,
    inner, outer]
  congr 1
  field_simp
  ring

private theorem lintegral_exp_div_dist {μ : ℝ} (hμ : 0 < μ) {x : E₃} (hx : x ≠ 0) :
    ∫⁻ y : E₃, ENNReal.ofReal (Real.exp (-(μ * ‖y‖)) / ‖x - y‖)
      = ENNReal.ofReal (4 * π * (2 / (μ ^ 3 * ‖x‖) - Real.exp (-(μ * ‖x‖))
        * (1 / μ ^ 2 + 2 / (μ ^ 3 * ‖x‖)))) := by
  set r := ‖x‖ with hr
  have r0 : 0 < r := norm_pos_iff.2 hx
  set u : E₃ := r⁻¹ • x with hu
  have unit : ‖u‖ = 1 := norm_smul_inv_norm hx
  have xu : x = r • u := by rw [hu, smul_inv_smul₀ r0.ne']
  set F : ℝ → ℝ → ℝ≥0∞ := fun ρ z =>
    ENNReal.ofReal (Real.exp (-(μ * ρ)) * (√(r ^ 2 + ρ ^ 2 - 2 * r * ρ * z))⁻¹) with hF
  have mF : Measurable (Function.uncurry F) := by
    rw [hF]
    fun_prop
  have point : ∀ y : E₃, ENNReal.ofReal (Real.exp (-(μ * ‖y‖)) / ‖x - y‖)
      = F ‖y‖ (⟪u, y⟫_ℝ / ‖y‖) := by
    intro y
    have e : ‖y‖ * (⟪u, y⟫_ℝ / ‖y‖) = ⟪u, y⟫_ℝ := by
      rcases eq_or_ne y 0 with rfl | hy
      · simp
      · rw [mul_div_cancel₀ _ (norm_ne_zero_iff.2 hy)]
    have dist : ‖x - y‖ ^ 2 = r ^ 2 + ‖y‖ ^ 2 - 2 * r * ‖y‖ * (⟪u, y⟫_ℝ / ‖y‖) := by
      rw [mul_assoc (2 * r), e, norm_sub_sq_real, ← hr]
      conv_lhs => rw [xu, real_inner_smul_left]
      ring
    rw [hF]
    dsimp only
    rw [← dist, Real.sqrt_sq (norm_nonneg _), div_eq_mul_inv]
  have angle : ∀ᵐ ρ : ℝ, ρ ∈ Ioi (0 : ℝ) → ENNReal.ofReal (ρ ^ 2)
        * ∫⁻ z in Ioo (-1 : ℝ) 1, F ρ z
      = ENNReal.ofReal 2 * ENNReal.ofReal (ρ ^ 2 * Real.exp (-(μ * ρ)) / max r ρ) := by
    filter_upwards [Measure.ae_ne volume r] with ρ hρr (hρ : 0 < ρ)
    have pos : ∀ z ∈ Icc (-1 : ℝ) 1, 0 < r ^ 2 + ρ ^ 2 - 2 * r * ρ * z := by
      intro z hz
      have h1 : 0 < (r - ρ) ^ 2 := pow_two_pos_of_ne_zero (sub_ne_zero.2 hρr.symm)
      nlinarith [mul_nonneg (mul_nonneg r0.le hρ.le) (sub_nonneg.2 hz.2)]
    have cont : ContinuousOn (fun z => Real.exp (-(μ * ρ))
        * (√(r ^ 2 + ρ ^ 2 - 2 * r * ρ * z))⁻¹) (Icc (-1) 1) :=
      continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun z hz =>
        (Real.sqrt_pos.2 (pos z hz)).ne')
    rw [hF]
    dsimp only
    rw [← ofReal_integral_eq_lintegral_ofReal (cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (ae_of_all _ fun z => by positivity),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_const_mul, integral_inv_sqrt_angle r0 hρ hρr.symm,
      ← ENNReal.ofReal_mul (sq_nonneg ρ), ← ENNReal.ofReal_mul zero_le_two]
    congr 1
    ring
  rw [lintegral_congr point, lintegral_norm_angle mF unit,
    setLIntegral_congr_fun_ae measurableSet_Ioi angle,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_radial_max hμ r0, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * π), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

/-- The potential of an exponential density is finite. -/
theorem integrable_exp_div_dist {μ : ℝ} (hμ : 0 < μ) {x : E₃} (hx : x ≠ 0) :
    Integrable fun y : E₃ => Real.exp (-(μ * ‖y‖)) / ‖x - y‖ := by
  have m : Measurable fun y : E₃ => Real.exp (-(μ * ‖y‖)) / ‖x - y‖ := by fun_prop
  refine (lintegral_ofReal_ne_top_iff_integrable m.aestronglyMeasurable
    (ae_of_all _ fun y => by positivity)).1 ?_
  rw [lintegral_exp_div_dist hμ hx]
  exact ENNReal.ofReal_ne_top

/-- **The Coulomb potential of an exponential density.** -/
theorem integral_exp_div_dist {μ : ℝ} (hμ : 0 < μ) {x : E₃} (hx : x ≠ 0) :
    ∫ y : E₃, Real.exp (-(μ * ‖y‖)) / ‖x - y‖
      = 4 * π * (2 / (μ ^ 3 * ‖x‖) - Real.exp (-(μ * ‖x‖))
        * (1 / μ ^ 2 + 2 / (μ ^ 3 * ‖x‖))) := by
  have nn : 0 ≤ 2 / (μ ^ 3 * ‖x‖) - Real.exp (-(μ * ‖x‖))
      * (1 / μ ^ 2 + 2 / (μ ^ 3 * ‖x‖)) := by
    have r0 : 0 < ‖x‖ := norm_pos_iff.2 hx
    have key : (2 + μ * ‖x‖) * Real.exp (-(μ * ‖x‖)) ≤ 2 := by
      have h : ∀ t : ℝ, 0 ≤ t → 2 + t ≤ 2 * Real.exp t := fun t ht => by
        have := Real.add_one_le_exp t
        linarith
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      exact h _ (by positivity)
    have e : 2 / (μ ^ 3 * ‖x‖) - Real.exp (-(μ * ‖x‖)) * (1 / μ ^ 2 + 2 / (μ ^ 3 * ‖x‖))
        = (2 - (2 + μ * ‖x‖) * Real.exp (-(μ * ‖x‖))) / (μ ^ 3 * ‖x‖) := by
      have := hμ.ne'
      have := r0.ne'
      field_simp
      ring
    rw [e]
    exact div_nonneg (sub_nonneg.2 key) (by positivity)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => by positivity)
    (integrable_exp_div_dist hμ hx).1, lintegral_exp_div_dist hμ hx,
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) nn)]

end PhysicsMath.Mathematics
