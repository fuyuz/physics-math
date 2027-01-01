module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The cosine transform of `(1 + u²)^(-3/2)`

`g(ξ) = ∫₀^∞ cos(ξu) (1 + u²)^(-3/2) du`. It equals `ξ K₁(ξ)` with the Bessel function of
Macdonald (`BassetIntegrals.lean`). `g(0) = 1`, `|g| ≤ 1`, `|g(ξ) - 1| ≤ |ξ|`, `|g(ξ)| ≤ 1/|ξ|`, and
`∫_x^∞ g(ξ)² dξ/ξ` grows like `ln(1/x)` for `x → 0`.

## Main definitions
- `algebraicWeight`, `algebraicCosine`

## Main results
- `algebraicCosine_zero`, `abs_algebraicCosine_le_one`, `abs_algebraicCosine_sub_one_le`,
  `abs_algebraicCosine_le_inv`
- `integrableOn_algebraicCosine_sq_div`, `tendsto_integral_algebraicCosine_sq_div`
- `integral_cexp_mul_algebraicWeight`: the Fourier transform on the whole line
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Real MeasureTheory Set Filter
open scoped Topology

/-- The function `(1 + u²)^(-3/2)`. -/
noncomputable def algebraicWeight (u : ℝ) : ℝ := (√(1 + u ^ 2) ^ 3)⁻¹

private theorem sqrt_pos' (u : ℝ) : 0 < √(1 + u ^ 2) := sqrt_pos.2 (by positivity)

theorem algebraicWeight_nonneg (u : ℝ) : 0 ≤ algebraicWeight u :=
  inv_nonneg.2 (pow_nonneg (sqrt_nonneg _) 3)

@[fun_prop]
theorem continuous_algebraicWeight : Continuous algebraicWeight :=
  Continuous.inv₀ (by fun_prop) fun u => pow_ne_zero 3 (sqrt_pos' u).ne'

theorem algebraicWeight_neg (u : ℝ) : algebraicWeight (-u) = algebraicWeight u := by
  simp only [algebraicWeight, neg_sq]

private theorem hasDerivAt_sqrt_one_add_sq (u : ℝ) :
    HasDerivAt (fun x => √(1 + x ^ 2)) (u / √(1 + u ^ 2)) u := by
  have h := ((hasDerivAt_pow 2 u).const_add 1).sqrt (by positivity)
  refine h.congr_deriv ?_
  have := (sqrt_pos' u).ne'
  push_cast
  field_simp

private theorem tendsto_inv_sqrt : Tendsto (fun u : ℝ => (√(1 + u ^ 2))⁻¹) atTop (𝓝 0) := by
  refine tendsto_inv_atTop_zero.comp (tendsto_atTop_mono' atTop ?_ tendsto_id)
  filter_upwards [eventually_ge_atTop 0] with u hu
  exact le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)

private theorem hasDerivAt_div_sqrt (u : ℝ) :
    HasDerivAt (fun x => x / √(1 + x ^ 2)) (algebraicWeight u) u := by
  have h := (hasDerivAt_id u).div (hasDerivAt_sqrt_one_add_sq u) (sqrt_pos' u).ne'
  refine h.congr_deriv ?_
  have h1 := (sqrt_pos' u).ne'
  have h2 : √(1 + u ^ 2) ^ 2 = 1 + u ^ 2 := sq_sqrt (by positivity)
  rw [algebraicWeight, id_eq]
  field_simp
  linear_combination h2

private theorem tendsto_div_sqrt : Tendsto (fun u : ℝ => u / √(1 + u ^ 2)) atTop (𝓝 1) := by
  have h : Tendsto (fun u : ℝ => (√((u ^ 2)⁻¹ + 1))⁻¹) atTop (𝓝 (√(0 + 1))⁻¹) :=
    (((tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop.add_const 1).sqrt).inv₀ (by simp)
  rw [zero_add, sqrt_one, inv_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with u hu
  have h1 : (u ^ 2)⁻¹ + 1 = (1 + u ^ 2) / u ^ 2 := by
    have := hu.ne'
    field_simp
  rw [h1, sqrt_div (by positivity), sqrt_sq hu.le, inv_div]

theorem integrableOn_algebraicWeight : IntegrableOn algebraicWeight (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun u _ => hasDerivAt_div_sqrt u)
    (fun u _ => algebraicWeight_nonneg u) tendsto_div_sqrt

/-- `∫₀^∞ (1 + u²)^(-3/2) du = 1`. -/
theorem integral_Ioi_algebraicWeight : ∫ u in Ioi (0 : ℝ), algebraicWeight u = 1 := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun u _ => hasDerivAt_div_sqrt u)
    (fun u _ => algebraicWeight_nonneg u) tendsto_div_sqrt]
  simp

private theorem hasDerivAt_neg_inv_sqrt (u : ℝ) :
    HasDerivAt (fun x => -(√(1 + x ^ 2))⁻¹) (u * algebraicWeight u) u := by
  have h := ((hasDerivAt_sqrt_one_add_sq u).inv (sqrt_pos' u).ne').neg
  refine h.congr_deriv ?_
  have := (sqrt_pos' u).ne'
  rw [algebraicWeight]
  field_simp

private theorem integrableOn_mul_algebraicWeight :
    IntegrableOn (fun u => u * algebraicWeight u) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), u * algebraicWeight u = 1 := by
  have h0 : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ u * algebraicWeight u := fun u hu =>
    mul_nonneg (le_of_lt hu) (algebraicWeight_nonneg u)
  have hl := tendsto_inv_sqrt.neg
  rw [neg_zero] at hl
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' (fun u _ => hasDerivAt_neg_inv_sqrt u) h0 hl, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun u _ => hasDerivAt_neg_inv_sqrt u) h0 hl]
  norm_num

theorem integrable_algebraicWeight : Integrable algebraicWeight := by
  have h := integrableOn_algebraicWeight
  have h2 : IntegrableOn algebraicWeight (Iic 0) := by
    have h3 := IntegrableOn.comp_neg_Iic (c := (0 : ℝ)) (f := algebraicWeight)
      (by
        rw [neg_zero]
        exact h.congr_set_ae Ioi_ae_eq_Ici.symm)
    simpa only [algebraicWeight_neg] using h3
  have h3 := h2.union h
  rwa [Iic_union_Ioi, integrableOn_univ] at h3

/-- `u (1 + u²)^(-3/2)` is integrable on the line; its integral vanishes because it is odd. -/
theorem integrable_mul_algebraicWeight : Integrable fun u => u * algebraicWeight u := by
  have h := integrableOn_mul_algebraicWeight.1
  have h2 : IntegrableOn (fun u => u * algebraicWeight u) (Iic 0) := by
    have h3 := IntegrableOn.comp_neg_Iic (c := (0 : ℝ))
      (f := fun u => u * algebraicWeight u)
      (by
        rw [neg_zero]
        exact h.congr_set_ae Ioi_ae_eq_Ici.symm)
    have h4 := h3.neg
    refine h4.congr_fun (fun u _ => ?_) measurableSet_Iic
    simp only [Pi.neg_apply, algebraicWeight_neg, neg_mul, neg_neg]
  have h3 := h2.union h
  rwa [Iic_union_Ioi, integrableOn_univ] at h3

theorem integral_mul_algebraicWeight : ∫ u, u * algebraicWeight u = 0 := by
  have h := integral_neg_eq_self (fun u : ℝ => u * algebraicWeight u) volume
  simp only [algebraicWeight_neg, neg_mul, integral_neg] at h
  exact neg_eq_self.1 h

/-- `g(ξ) = ∫₀^∞ cos(ξu) (1 + u²)^(-3/2) du`. -/
noncomputable def algebraicCosine (ξ : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), Real.cos (ξ * u) * algebraicWeight u

private theorem norm_cos_mul_weight_le (ξ u : ℝ) :
    ‖Real.cos (ξ * u) * algebraicWeight u‖ ≤ algebraicWeight u := by
  rw [norm_mul, Real.norm_of_nonneg (algebraicWeight_nonneg u)]
  exact mul_le_of_le_one_left (algebraicWeight_nonneg u) (abs_cos_le_one _)

private theorem integrableOn_cos_mul_weight (ξ : ℝ) :
    IntegrableOn (fun u => Real.cos (ξ * u) * algebraicWeight u) (Ioi 0) :=
  integrableOn_algebraicWeight.mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall (norm_cos_mul_weight_le ξ))

theorem algebraicCosine_zero : algebraicCosine 0 = 1 := by
  simp [algebraicCosine, integral_Ioi_algebraicWeight]

theorem algebraicCosine_neg (ξ : ℝ) : algebraicCosine (-ξ) = algebraicCosine ξ := by
  simp only [algebraicCosine, neg_mul, Real.cos_neg]

@[fun_prop]
theorem continuous_algebraicCosine : Continuous algebraicCosine :=
  continuous_of_dominated
    (fun _ => Continuous.aestronglyMeasurable (by fun_prop))
    (fun ξ => Eventually.of_forall (norm_cos_mul_weight_le ξ))
    integrableOn_algebraicWeight (Eventually.of_forall fun u => by fun_prop)

theorem abs_algebraicCosine_le_one (ξ : ℝ) : |algebraicCosine ξ| ≤ 1 := by
  rw [← Real.norm_eq_abs, algebraicCosine, ← integral_Ioi_algebraicWeight]
  exact norm_integral_le_of_norm_le integrableOn_algebraicWeight
    (Eventually.of_forall (norm_cos_mul_weight_le ξ))

theorem abs_algebraicCosine_sub_one_le (ξ : ℝ) : |algebraicCosine ξ - 1| ≤ |ξ| := by
  obtain ⟨hi, hv⟩ := integrableOn_mul_algebraicWeight
  have h : algebraicCosine ξ - 1
      = ∫ u in Ioi (0 : ℝ), (Real.cos (ξ * u) - 1) * algebraicWeight u := by
    have e := integral_sub (integrableOn_cos_mul_weight ξ) integrableOn_algebraicWeight
    rw [integral_Ioi_algebraicWeight] at e
    rw [algebraicCosine, ← e]
    simp only [sub_mul, one_mul]
  have h2 : |ξ| = ∫ u in Ioi (0 : ℝ), |ξ| * (u * algebraicWeight u) := by
    rw [integral_const_mul, hv, mul_one]
  rw [h, h2, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  rw [norm_mul, Real.norm_of_nonneg (algebraicWeight_nonneg u), Real.norm_eq_abs, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (algebraicWeight_nonneg u)
  have h3 := Real.abs_cos_sub_cos_le (ξ * u) 0
  rwa [Real.cos_zero, sub_zero, abs_mul, abs_of_pos hu] at h3

/-- **The decay of `g`**: `|g(ξ)| ≤ 1/|ξ|`, by one integration by parts. -/
theorem abs_algebraicCosine_le_inv {ξ : ℝ} (hξ : ξ ≠ 0) : |algebraicCosine ξ| ≤ |ξ|⁻¹ := by
  obtain ⟨hi, hv⟩ := integrableOn_mul_algebraicWeight
  -- the derivative of the weight
  set w' : ℝ → ℝ := fun u => -(3 * (u * algebraicWeight u) * (1 + u ^ 2)⁻¹) with hw'
  have hw : ∀ u, HasDerivAt algebraicWeight (w' u) u := by
    intro u
    have h := ((hasDerivAt_sqrt_one_add_sq u).pow 3).inv (pow_ne_zero 3 (sqrt_pos' u).ne')
    refine h.congr_deriv ?_
    have h1 := (sqrt_pos' u).ne'
    have h2 : √(1 + u ^ 2) ^ 2 = 1 + u ^ 2 := sq_sqrt (by positivity)
    simp only [hw', algebraicWeight, Nat.cast_ofNat, Pi.pow_apply]
    generalize √(1 + u ^ 2) = s at h1 h2 ⊢
    rw [← h2]
    field_simp
    norm_num [mul_comm]
  have hw'le : ∀ u, 0 ≤ u → ‖w' u‖ ≤ 3 * (u * algebraicWeight u) := by
    intro u hu
    have h0 : 0 ≤ 3 * (u * algebraicWeight u) :=
      mul_nonneg zero_le_three (mul_nonneg hu (algebraicWeight_nonneg u))
    rw [hw', norm_neg, Real.norm_of_nonneg (mul_nonneg h0 (by positivity))]
    exact mul_le_of_le_one_right h0 (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg u)))
  have hwi : IntegrableOn w' (Ioi 0) := by
    refine (hi.const_mul 3).mono' (Measurable.aestronglyMeasurable (by rw [hw']; fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    exact hw'le u hu.le
  have hweight : Tendsto algebraicWeight atTop (𝓝 0) := by
    have h := tendsto_inv_sqrt.pow 3
    rw [zero_pow three_ne_zero] at h
    exact h.congr fun u => by rw [algebraicWeight, inv_pow]
  have hwv : ∫ u in Ioi (0 : ℝ), -w' u = 1 := by
    rw [integral_neg, integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ => hw u) hwi hweight]
    simp [algebraicWeight]
  have hsw : IntegrableOn (fun u => Real.sin (ξ * u) * w' u) (Ioi 0) := by
    refine hwi.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun u => ?_)
    exact abs_sin_le_one _
  -- integration by parts
  have hparts : algebraicCosine ξ = -(ξ⁻¹ * ∫ u in Ioi (0 : ℝ), Real.sin (ξ * u) * w' u) := by
    have hF : ∀ u, HasDerivAt (fun x => Real.sin (ξ * x) * algebraicWeight x / ξ)
        (Real.cos (ξ * u) * algebraicWeight u + ξ⁻¹ * (Real.sin (ξ * u) * w' u)) u := by
      intro u
      have h := ((((hasDerivAt_id u).const_mul ξ).sin).mul (hw u)).div_const ξ
      refine h.congr_deriv ?_
      simp only [id_eq]
      field_simp
    have hlim : Tendsto (fun x => Real.sin (ξ * x) * algebraicWeight x / ξ) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x => Real.sin (ξ * x) * algebraicWeight x) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun x => ?_) hweight
        rw [norm_mul, Real.norm_of_nonneg (algebraicWeight_nonneg x)]
        exact mul_le_of_le_one_left (algebraicWeight_nonneg x) (abs_sin_le_one _)
      simpa using h1.div_const ξ
    have hint := (integrableOn_cos_mul_weight ξ).add (hsw.const_mul ξ⁻¹)
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun u _ => hF u) hint hlim
    rw [integral_add (integrableOn_cos_mul_weight ξ) (hsw.const_mul ξ⁻¹), integral_const_mul,
      mul_zero, Real.sin_zero, zero_mul, zero_div, sub_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  rw [hparts, abs_neg, abs_mul, abs_inv]
  refine mul_le_of_le_one_right (inv_nonneg.2 (abs_nonneg _)) ?_
  rw [← hwv, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hwi.neg ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  have h0 : w' u ≤ 0 := by
    refine neg_nonpos.2 (mul_nonneg (mul_nonneg zero_le_three
      (mul_nonneg hu.le (algebraicWeight_nonneg u))) (by positivity))
  rw [norm_mul, Real.norm_of_nonpos h0]
  exact mul_le_of_le_one_left (neg_nonneg.2 h0) (abs_sin_le_one _)

/-- `g(ξ)²/ξ` is integrable away from the origin. -/
theorem integrableOn_algebraicCosine_sq_div {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun ξ => algebraicCosine ξ ^ 2 / ξ) (Ioi x) := by
  have h3 : IntegrableOn (fun ξ : ℝ => ξ ^ (-3 : ℝ)) (Ioi x) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hx
  refine h3.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ (hξ : x < ξ)
  have hξ0 : 0 < ξ := hx.trans hξ
  have h1 := abs_algebraicCosine_le_inv hξ0.ne'
  rw [abs_of_pos hξ0] at h1
  have h2 : algebraicCosine ξ ^ 2 ≤ (ξ⁻¹) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have e : ξ ^ (-3 : ℝ) = (ξ⁻¹) ^ 2 / ξ := by
    rw [rpow_neg hξ0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
    field_simp
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hξ0.le), e]
  exact div_le_div_of_nonneg_right h2 hξ0.le

/-- `∫_x^∞ g(ξ)² dξ/ξ` grows like `ln(1/x)` for `x → 0`. -/
theorem tendsto_integral_algebraicCosine_sq_div :
    Tendsto (fun x => (∫ ξ in Ioi x, algebraicCosine ξ ^ 2 / ξ) / log x⁻¹) (𝓝[>] 0) (𝓝 1) := by
  set C := ∫ ξ in Ioi (1 : ℝ), algebraicCosine ξ ^ 2 / ξ with hC
  have hlog : Tendsto (fun x : ℝ => log x⁻¹) (𝓝[>] 0) atTop :=
    tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  -- the difference to the logarithm is bounded
  have hb : ∀ x ∈ Ioo (0 : ℝ) 1,
      |(∫ ξ in Ioi x, algebraicCosine ξ ^ 2 / ξ) - log x⁻¹| ≤ 2 + |C| := by
    intro x hx
    have hint := integrableOn_algebraicCosine_sq_div hx.1
    have h1 : IntervalIntegrable (fun ξ => algebraicCosine ξ ^ 2 / ξ) volume x 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.2.le).2
        (hint.mono_set Ioc_subset_Ioi_self)
    have h2 : IntervalIntegrable (fun ξ : ℝ => ξ⁻¹) volume x 1 :=
      intervalIntegral.intervalIntegrable_inv
        (fun ξ hξ => by
          rw [uIcc_of_le hx.2.le] at hξ
          exact (hx.1.trans_le hξ.1).ne') continuousOn_id
    have h3 := intervalIntegral.integral_interval_add_Ioi hint
      (integrableOn_algebraicCosine_sq_div one_pos)
    have h4 : log x⁻¹ = ∫ ξ in x..1, ξ⁻¹ := by
      rw [integral_inv_of_pos hx.1 one_pos, one_div]
    have h5 : ‖∫ ξ in x..1, (algebraicCosine ξ ^ 2 / ξ - ξ⁻¹)‖ ≤ 2 * |1 - x| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun ξ hξ => ?_
      rw [uIoc_of_le hx.2.le] at hξ
      have hξ0 : 0 < ξ := hx.1.trans hξ.1
      have h6 := abs_algebraicCosine_sub_one_le ξ
      rw [abs_of_pos hξ0] at h6
      have h7 : |algebraicCosine ξ + 1| ≤ 2 := by
        have := abs_le.1 (abs_algebraicCosine_le_one ξ)
        exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
      have e : algebraicCosine ξ ^ 2 / ξ - ξ⁻¹
          = (algebraicCosine ξ - 1) * (algebraicCosine ξ + 1) / ξ := by ring
      rw [e, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hξ0, div_le_iff₀ hξ0, mul_comm 2]
      exact mul_le_mul h6 h7 (abs_nonneg _) hξ0.le
    rw [intervalIntegral.integral_sub h1 h2, ← h4, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 hx.2.le)] at h5
    have h8 : (∫ ξ in Ioi x, algebraicCosine ξ ^ 2 / ξ) - log x⁻¹
        = ((∫ ξ in x..1, algebraicCosine ξ ^ 2 / ξ) - log x⁻¹) + C := by
      rw [← h3, hC]
      ring
    rw [h8]
    refine (abs_add_le _ _).trans (add_le_add (h5.trans ?_) le_rfl)
    linarith [hx.1]
  have h0 : Tendsto (fun x => ((∫ ξ in Ioi x, algebraicCosine ξ ^ 2 / ξ) - log x⁻¹) / log x⁻¹)
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (Tendsto.div_atTop (tendsto_const_nhds (x := 2 + |C|)) hlog)
    filter_upwards [Ioo_mem_nhdsGT one_pos, hlog.eventually_gt_atTop 0] with x hx hl
    rw [norm_div, Real.norm_of_nonneg hl.le]
    exact div_le_div_of_nonneg_right (hb x hx) hl.le
  have h1 := h0.add_const 1
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [hlog.eventually_gt_atTop 0] with x hl
  rw [sub_div, div_self hl.ne', sub_add_cancel]

/-- **The Fourier transform of `(1 + u²)^(-3/2)` on the line** is `2 g(ξ)`. -/
theorem integral_cexp_mul_algebraicWeight (ξ : ℝ) :
    ∫ u : ℝ, Complex.exp (Complex.I * (ξ * u : ℝ)) * (algebraicWeight u : ℂ)
      = 2 * (algebraicCosine ξ : ℂ) := by
  have hw := integrable_algebraicWeight
  set F : ℝ → ℂ := fun u => Complex.exp (Complex.I * (ξ * u : ℝ)) * (algebraicWeight u : ℂ)
    with hF
  have hFi : Integrable F := by
    refine hw.mono' (by rw [hF]; exact Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun u => ?_)
    rw [hF, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (algebraicWeight_nonneg u)]
  have h1 : ∫ u in Iic (0 : ℝ), F u = ∫ u in Ioi (0 : ℝ), F (-u) := by
    rw [integral_comp_neg_Ioi (0 : ℝ) F, neg_zero]
  have h2 : ∀ u, F u + F (-u) = ((2 * (Real.cos (ξ * u) * algebraicWeight u) : ℝ) : ℂ) := by
    intro u
    simp only [hF, algebraicWeight_neg, mul_neg, Complex.ofReal_neg, ← add_mul]
    rw [mul_comm Complex.I, Complex.exp_mul_I, show -(((ξ * u : ℝ) : ℂ) * Complex.I)
        = (-((ξ * u : ℝ) : ℂ)) * Complex.I by ring, Complex.exp_mul_I, Complex.cos_neg,
      Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  rw [← intervalIntegral.integral_Iic_add_Ioi hFi.integrableOn hFi.integrableOn (b := 0), h1,
    ← integral_add hFi.comp_neg.integrableOn hFi.integrableOn]
  simp only [add_comm (F (-_)), h2]
  rw [integral_complex_ofReal, integral_const_mul, algebraicCosine]
  push_cast
  ring

end PhysicsMath.Mathematics
