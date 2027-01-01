module

public import PhysicsMath.Mathematics.BassetIntegrals
public import PhysicsMath.Mathematics.ExponentialIntegralLog

/-!
# Products of `K₀` and `K₁`

`d/dx (x K₀K₁) = -x (K₀² + K₁²)` and `d/dx ((x²/2)(K₁² - K₀²)) = -x K₀²`, so the integrals of
`x K₀²` and `x (K₀² + K₁²)` up to infinity are elementary. At zero `x K₁ → 1` and
`K₀ + log(x/2) + γ → 0`. Here `K₀ = macdonaldIm 0` and `K₁ = macdonaldMoment 0 1`.

## Main results
- `one_sub_le_mul_macdonaldMoment_one`, `mul_macdonaldMoment_one_le`, `mul_macdonaldMoment_one_le_exp`
- `tendsto_macdonaldIm_zero_add_log`
- `integral_Ioi_mul_macdonaldIm_sq`, `integral_Ioi_mul_macdonald_sq_add_sq`

## References
- NIST Digital Library of Mathematical Functions, §10.29, §10.31
-/

@[expose] public section

open Real MeasureTheory Set Filter
open scoped Topology

namespace PhysicsMath.Mathematics

variable {x : ℝ}

theorem macdonaldMoment_one_pos (hx : 0 < x) : 0 < macdonaldMoment 0 1 x := by
  have h := algebraicCosine_eq_mul_macdonald hx
  rw [algebraicCosine_eq_integral_exp] at h
  have hg : 0 < ∫ s in Ioi (0 : ℝ), exp (-s - x ^ 2 / (4 * s)) := by
    have : NeZero (volume.restrict (Ioi (0 : ℝ))) := ⟨by
      rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioi]
      exact ENNReal.top_ne_zero⟩
    refine integral_exp_pos ((integrableOn_exp_neg_Ioi 0).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    rw [norm_of_nonneg (exp_pos _).le, exp_le_exp]
    exact sub_le_self _ (div_nonneg (sq_nonneg _) (mul_nonneg zero_le_four hs.le))
  exact pos_of_mul_pos_right (h ▸ hg) hx.le

/-- `K₀ ≤ K₁`. -/
theorem macdonaldIm_zero_le_macdonaldMoment_one (hx : 0 < x) :
    macdonaldIm 0 x ≤ macdonaldMoment 0 1 x := by
  have h : ∀ n, IntegrableOn (fun t => cosh t ^ n * exp (-(x * cosh t)) * cos (0 * t)) (Ioi 0) :=
    fun n => integrableOn_macdonald 0 n hx
  refine setIntegral_mono_on (h 0) (h 1) measurableSet_Ioi fun t _ => ?_
  simp only [zero_mul, cos_zero, mul_one, pow_zero, one_mul, pow_one]
  exact le_mul_of_one_le_left (exp_pos _).le (one_le_cosh t)

/-- `x K₁ = ∫₀^∞ e^{-s - x²/(4s)} ds`. -/
private theorem mul_macdonaldMoment_one_eq (hx : 0 < x) :
    x * macdonaldMoment 0 1 x = ∫ s in Ioi (0 : ℝ), exp (-s - x ^ 2 / (4 * s)) := by
  rw [← algebraicCosine_eq_mul_macdonald hx, algebraicCosine_eq_integral_exp]

/-- `x K₁(x) ≤ 1`. -/
theorem mul_macdonaldMoment_one_le (hx : 0 < x) : x * macdonaldMoment 0 1 x ≤ 1 := by
  rw [← algebraicCosine_eq_mul_macdonald hx]
  exact (le_abs_self _).trans (abs_algebraicCosine_le_one x)

/-- `1 - x ≤ x K₁(x)`. -/
theorem one_sub_le_mul_macdonaldMoment_one (hx : 0 < x) : 1 - x ≤ x * macdonaldMoment 0 1 x := by
  rw [← algebraicCosine_eq_mul_macdonald hx]
  have h := (abs_le.1 (abs_algebraicCosine_sub_one_le x)).1
  rw [abs_of_pos hx] at h
  linarith

/-- **The exponential decay**: `x K₁(x) ≤ (1 + x) e^{-x}`. -/
theorem mul_macdonaldMoment_one_le_exp (hx : 0 < x) :
    x * macdonaldMoment 0 1 x ≤ (1 + x) * exp (-x) := by
  have hF : ∀ t : ℝ, HasDerivAt (fun t => -(exp (-(x * cosh t))) / x)
      (sinh t * exp (-(x * cosh t))) t := by
    intro t
    refine ((((hasDerivAt_cosh t).const_mul x).neg.exp).neg.div_const x).congr_deriv ?_
    simp only [Pi.neg_apply]
    have := hx.ne'
    field_simp
  have hlim : Tendsto (fun t => -(exp (-(x * cosh t))) / x) atTop (𝓝 0) := by
    have h1 : Tendsto cosh atTop atTop := by
      refine tendsto_atTop_mono (fun t => ?_) (tendsto_exp_atTop.atTop_div_const two_pos)
      rw [cosh_eq]
      have := exp_pos (-t)
      linarith
    have h2 : Tendsto (fun t => exp (-(x * cosh t))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (h1.const_mul_atTop hx)
    simpa using h2.neg.div_const x
  have hs : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ sinh t * exp (-(x * cosh t)) := fun t ht =>
    mul_nonneg (sinh_nonneg_iff.2 (le_of_lt ht)) (exp_pos _).le
  have hsi := integrableOn_Ioi_deriv_of_nonneg' (fun t _ => hF t) hs hlim
  have hsv : ∫ t in Ioi 0, sinh t * exp (-(x * cosh t)) = exp (-x) / x := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ => hF t) hs hlim, cosh_zero, mul_one]
    ring
  have hc : IntegrableOn (fun t => cosh t * exp (-(x * cosh t))) (Ioi 0) := by
    refine (integrableOn_macdonald 0 1 hx).congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [zero_mul, cos_zero, mul_one, pow_one]
  have hrest : IntegrableOn (fun t => exp (-t) * exp (-(x * cosh t))) (Ioi 0) := by
    refine (hc.sub hsi).congr_fun (fun t _ => ?_) measurableSet_Ioi
    rw [Pi.sub_apply, ← sub_mul, cosh_sub_sinh]
  have hsum : macdonaldMoment 0 1 x = exp (-x) / x
      + ∫ t in Ioi 0, exp (-t) * exp (-(x * cosh t)) := by
    rw [← hsv, ← integral_add hsi hrest]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    have e : sinh t + exp (-t) = cosh t := by
      rw [← cosh_sub_sinh]
      ring
    simp only [zero_mul, cos_zero, mul_one, pow_one]
    rw [← add_mul, e]
  have h1 : ∫ t in Ioi 0, exp (-t) * exp (-(x * cosh t)) ≤ exp (-x) := by
    refine (setIntegral_mono_on hrest ((integrableOn_exp_neg_Ioi 0).mul_const (exp (-x)))
      measurableSet_Ioi fun t _ => ?_).trans_eq
      (by rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul])
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg ?_)) (exp_pos _).le
    exact le_mul_of_one_le_right hx.le (one_le_cosh t)
  rw [hsum, mul_add, mul_div_cancel₀ _ hx.ne', add_mul, one_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 hx.le)

/-- `K₀(x) = ∫_{x/2}^∞ e^{-s - x²/(4s)} ds/s`. -/
private theorem macdonaldIm_zero_eq_integral (hx : 0 < x) :
    macdonaldIm 0 x = ∫ s in Ioi (x / 2), exp (-s - x ^ 2 / (4 * s)) / s := by
  set f : ℝ → ℝ := fun t => x / 2 * exp t with hf
  have hd : ∀ t, HasDerivAt f (f t) t := fun t => (hasDerivAt_exp t).const_mul (x / 2)
  have hx2 : 0 < x / 2 := div_pos hx two_pos
  have hf0 : ∀ t, 0 < f t := fun t => mul_pos hx2 (exp_pos t)
  have hinj : InjOn f (Ioi 0) := fun a _ b _ h => exp_injective (mul_left_cancel₀ hx2.ne' h)
  have himg : f '' Ioi 0 = Ioi (x / 2) := by
    refine Subset.antisymm ?_ fun s (hs : x / 2 < s) => ⟨log (s / (x / 2)), ?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact lt_mul_of_one_lt_right hx2 (one_lt_exp_iff.2 ht)
    · exact log_pos ((one_lt_div hx2).2 hs)
    · simp only [hf]
      rw [exp_log (div_pos (hx2.trans hs) hx2), mul_div_cancel₀ _ hx2.ne']
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t _ => (hd t).hasDerivWithinAt) hinj (fun s => exp (-s - x ^ 2 / (4 * s)) / s)
  rw [himg] at h
  rw [h, macdonaldIm, macdonaldMoment]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have e : -(f t) - x ^ 2 / (4 * f t) = -(x * cosh t) := by
    simp only [hf, cosh_eq, exp_neg]
    have := hx.ne'
    have := (exp_pos t).ne'
    field_simp
    ring
  simp only [pow_zero, one_mul, zero_mul, cos_zero, mul_one]
  rw [abs_of_pos (hf0 t), e, smul_eq_mul, mul_div_cancel₀ _ (hf0 t).ne']

/-- **The logarithm of `K₀` at zero**: `K₀(x) + log(x/2) + γ → 0`. -/
theorem tendsto_macdonaldIm_zero_add_log :
    Tendsto (fun x => macdonaldIm 0 x + log (x / 2) + eulerMascheroniConstant) (𝓝[>] 0) (𝓝 0) := by
  have h2 : Tendsto (fun x : ℝ => x / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := (tendsto_id.div_const (2 : ℝ)).mono_left (nhdsWithin_le_nhds (a := (0 : ℝ))
        (s := Ioi 0))
      rwa [zero_div] at h
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x) using div_pos hx two_pos
  have hE := (tendsto_integral_exp_neg_div_add_log.comp h2).add_const eulerMascheroniConstant
  rw [neg_add_cancel] at hE
  have hD : Tendsto (fun x : ℝ => (∫ s in Ioi (x / 2), exp (-s) / s) - macdonaldIm 0 x)
      (𝓝[>] 0) (𝓝 0) := by
    have hbound : ∀ x : ℝ, 0 < x →
        ‖(∫ s in Ioi (x / 2), exp (-s) / s) - macdonaldIm 0 x‖ ≤ x / 2 := by
      intro x hx
      have hx2 : 0 < x / 2 := div_pos hx two_pos
      have hi := integrableOn_exp_neg_div_Ioi hx2
      have hi2 : IntegrableOn (fun s => exp (-s - x ^ 2 / (4 * s)) / s) (Ioi (x / 2)) := by
        refine hi.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : x / 2 < s)
        have hs0 := hx2.trans hs
        rw [norm_of_nonneg (div_nonneg (exp_pos _).le hs0.le)]
        exact div_le_div_of_nonneg_right (exp_le_exp.2 (sub_le_self _
          (div_nonneg (sq_nonneg _) (mul_nonneg zero_le_four hs0.le)))) hs0.le
      have hr : IntegrableOn (fun s : ℝ => x ^ 2 / 4 * s ^ (-2 : ℝ)) (Ioi (x / 2)) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num) hx2).const_mul _
      have hv : ∫ s in Ioi (x / 2), x ^ 2 / 4 * s ^ (-2 : ℝ) = x / 2 := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hx2,
          show (-2 : ℝ) + 1 = -1 by norm_num, rpow_neg_one]
        have := hx.ne'
        field_simp
        ring
      rw [macdonaldIm_zero_eq_integral hx, ← integral_sub hi hi2]
      refine le_trans ?_ hv.le
      refine norm_integral_le_of_norm_le hr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : x / 2 < s)
      have hs0 := hx2.trans hs
      set q := x ^ 2 / (4 * s) with hq
      have hq0 : 0 ≤ q := div_nonneg (sq_nonneg _) (mul_nonneg zero_le_four hs0.le)
      have e1 : exp (-s - q) = exp (-s) * exp (-q) := by rw [sub_eq_add_neg, exp_add]
      have h1 : 0 ≤ 1 - exp (-q) := sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 hq0))
      have h3 : 1 - exp (-q) ≤ q := by linarith [add_one_le_exp (-q)]
      have h4 : exp (-s) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 hs0.le)
      have e2 : exp (-s) / s - exp (-s - q) / s = exp (-s) * (1 - exp (-q)) / s := by
        rw [e1]
        ring
      have e3 : x ^ 2 / 4 * s ^ (-2 : ℝ) = q / s := by
        rw [rpow_neg hs0.le, rpow_two, hq]
        have := hs0.ne'
        field_simp
      rw [e2, e3, norm_of_nonneg (div_nonneg (mul_nonneg (exp_pos _).le h1) hs0.le)]
      exact div_le_div_of_nonneg_right
        ((mul_le_of_le_one_left h1 h4).trans h3) hs0.le
    refine squeeze_zero_norm' (a := fun x : ℝ => x / 2) ?_ (h2.mono_right nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with x hx using hbound x hx
  have h := hE.sub hD
  rw [sub_zero] at h
  refine h.congr fun x => ?_
  simp only [Function.comp_apply]
  ring

/-- `d/dx (x K₀K₁) = -x (K₀² + K₁²)`. -/
theorem hasDerivAt_mul_macdonald_mul (hx : 0 < x) :
    HasDerivAt (fun y => y * macdonaldIm 0 y * macdonaldMoment 0 1 y)
      (-(x * (macdonaldIm 0 x ^ 2 + macdonaldMoment 0 1 x ^ 2))) x := by
  refine (((hasDerivAt_id' x).mul (hasDerivAt_macdonaldIm 0 hx)).mul
    (hasDerivAt_macdonaldMoment_one hx)).congr_deriv ?_
  have := hx.ne'
  simp only [Pi.mul_apply]
  field_simp
  ring

/-- `d/dx ((x²/2)(K₁² - K₀²)) = -x K₀²`. -/
theorem hasDerivAt_sq_mul_macdonald_sq_sub (hx : 0 < x) :
    HasDerivAt (fun y => y ^ 2 / 2 * (macdonaldMoment 0 1 y ^ 2 - macdonaldIm 0 y ^ 2))
      (-(x * macdonaldIm 0 x ^ 2)) x := by
  refine (((hasDerivAt_pow 2 x).div_const 2).mul
    (((hasDerivAt_macdonaldMoment_one hx).pow 2).sub
      ((hasDerivAt_macdonaldIm 0 hx).pow 2))).congr_deriv ?_
  have := hx.ne'
  simp only [Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat]
  field_simp
  ring

private theorem tendsto_mul_macdonaldMoment_one_atTop :
    Tendsto (fun y => y * macdonaldMoment 0 1 y) atTop (𝓝 0) := by
  have h : Tendsto (fun y : ℝ => exp (-y) + y ^ 1 * exp (-y)) atTop (𝓝 (0 + 0)) :=
    tendsto_exp_neg_atTop_nhds_zero.add (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
  rw [add_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_gt_atTop 0] with y hy
    exact mul_nonneg hy.le (macdonaldMoment_one_pos hy).le
  · filter_upwards [eventually_gt_atTop 0] with y hy
    refine (mul_macdonaldMoment_one_le_exp hy).trans_eq ?_
    ring

private theorem tendsto_mul_macdonaldIm_atTop :
    Tendsto (fun y => y * macdonaldIm 0 y) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ tendsto_mul_macdonaldMoment_one_atTop
  · filter_upwards [eventually_gt_atTop 0] with y hy
    exact mul_nonneg hy.le (macdonaldIm_zero_pos hy).le
  · filter_upwards [eventually_gt_atTop 0] with y hy
    exact mul_le_mul_of_nonneg_left (macdonaldIm_zero_le_macdonaldMoment_one hy) hy.le

private theorem tendsto_mul_macdonald_mul_atTop :
    Tendsto (fun y => y * macdonaldIm 0 y * macdonaldMoment 0 1 y) atTop (𝓝 0) := by
  have h := tendsto_mul_macdonaldIm_atTop.mul (tendsto_macdonaldMoment_atTop 0 1)
  rwa [mul_zero] at h

private theorem tendsto_sq_mul_macdonald_sq_sub_atTop :
    Tendsto (fun y => y ^ 2 / 2 * (macdonaldMoment 0 1 y ^ 2 - macdonaldIm 0 y ^ 2)) atTop
      (𝓝 0) := by
  have h := ((tendsto_mul_macdonaldMoment_one_atTop.pow 2).sub
    (tendsto_mul_macdonaldIm_atTop.pow 2)).div_const 2
  rw [zero_pow two_ne_zero, sub_zero, zero_div] at h
  exact h.congr fun y => by ring

private theorem integrableOn_and_integral_mul_macdonaldIm_sq (hx : 0 < x) :
    IntegrableOn (fun y => y * macdonaldIm 0 y ^ 2) (Ioi x) ∧
      ∫ y in Ioi x, y * macdonaldIm 0 y ^ 2
        = x ^ 2 / 2 * (macdonaldMoment 0 1 x ^ 2 - macdonaldIm 0 x ^ 2) := by
  have hd : ∀ y ∈ Ici x, HasDerivAt
      (fun y => -(y ^ 2 / 2 * (macdonaldMoment 0 1 y ^ 2 - macdonaldIm 0 y ^ 2)))
      (y * macdonaldIm 0 y ^ 2) y := fun y hy => by
    have h := (hasDerivAt_sq_mul_macdonald_sq_sub (hx.trans_le hy)).neg
    rwa [neg_neg] at h
  have h0 : ∀ y ∈ Ioi x, 0 ≤ y * macdonaldIm 0 y ^ 2 := fun y hy =>
    mul_nonneg (hx.trans hy).le (sq_nonneg _)
  have hl := tendsto_sq_mul_macdonald_sq_sub_atTop.neg
  rw [neg_zero] at hl
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd h0 hl, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd h0 hl, zero_sub, neg_neg]

theorem integrableOn_mul_macdonaldIm_sq (hx : 0 < x) :
    IntegrableOn (fun y => y * macdonaldIm 0 y ^ 2) (Ioi x) :=
  (integrableOn_and_integral_mul_macdonaldIm_sq hx).1

/-- `∫_x^∞ y K₀² dy = (x²/2)(K₁² - K₀²)`. -/
theorem integral_Ioi_mul_macdonaldIm_sq (hx : 0 < x) :
    ∫ y in Ioi x, y * macdonaldIm 0 y ^ 2
      = x ^ 2 / 2 * (macdonaldMoment 0 1 x ^ 2 - macdonaldIm 0 x ^ 2) :=
  (integrableOn_and_integral_mul_macdonaldIm_sq hx).2

private theorem integrableOn_and_integral_mul_macdonald_sq_add_sq (hx : 0 < x) :
    IntegrableOn (fun y => y * (macdonaldIm 0 y ^ 2 + macdonaldMoment 0 1 y ^ 2)) (Ioi x) ∧
      ∫ y in Ioi x, y * (macdonaldIm 0 y ^ 2 + macdonaldMoment 0 1 y ^ 2)
        = x * macdonaldIm 0 x * macdonaldMoment 0 1 x := by
  have hd : ∀ y ∈ Ici x, HasDerivAt (fun y => -(y * macdonaldIm 0 y * macdonaldMoment 0 1 y))
      (y * (macdonaldIm 0 y ^ 2 + macdonaldMoment 0 1 y ^ 2)) y := fun y hy => by
    have h := (hasDerivAt_mul_macdonald_mul (hx.trans_le hy)).neg
    rwa [neg_neg] at h
  have h0 : ∀ y ∈ Ioi x, 0 ≤ y * (macdonaldIm 0 y ^ 2 + macdonaldMoment 0 1 y ^ 2) :=
    fun y hy => mul_nonneg (hx.trans hy).le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hl := tendsto_mul_macdonald_mul_atTop.neg
  rw [neg_zero] at hl
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd h0 hl, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd h0 hl, zero_sub, neg_neg]

theorem integrableOn_mul_macdonald_sq_add_sq (hx : 0 < x) :
    IntegrableOn (fun y => y * (macdonaldIm 0 y ^ 2 + macdonaldMoment 0 1 y ^ 2)) (Ioi x) :=
  (integrableOn_and_integral_mul_macdonald_sq_add_sq hx).1

/-- `∫_x^∞ y (K₀² + K₁²) dy = x K₀K₁`. -/
theorem integral_Ioi_mul_macdonald_sq_add_sq (hx : 0 < x) :
    ∫ y in Ioi x, y * (macdonaldIm 0 y ^ 2 + macdonaldMoment 0 1 y ^ 2)
      = x * macdonaldIm 0 x * macdonaldMoment 0 1 x :=
  (integrableOn_and_integral_mul_macdonald_sq_add_sq hx).2

end PhysicsMath.Mathematics
