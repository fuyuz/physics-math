module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Two integrals with inverse square roots

Pure analysis; no physical assumption is used.

## Main results
- `integral_inv_sqrt_mul_sqrt`: `∫_0^1 dv/(√v √(a - 2v)) = √2 arcsin √(2/a)` for `a > 2`
- `integral_inv_sqrt_mul_rpow`: `∫_0^1 dv/(√v (a - 2v)^{3/2}) = 2/(a √(a - 2))` for `a > 2`
-/

@[expose] public section

open Real Set MeasureTheory intervalIntegral

namespace PhysicsMath.Mathematics

variable {a : ℝ}

theorem intervalIntegrable_one_div_sqrt : IntervalIntegrable (fun v => 1 / √v) volume 0 1 := by
  refine (intervalIntegrable_rpow' (a := 0) (b := 1) (r := -(1 / 2)) (by norm_num)).congr
    fun v hv => ?_
  rw [uIoc_of_le zero_le_one] at hv
  rw [rpow_neg hv.1.le, ← sqrt_eq_rpow, one_div]

theorem integral_inv_sqrt_mul_sqrt (ha : 2 < a) :
    ∫ v in (0 : ℝ)..1, 1 / (√v * √(a - 2 * v)) = √2 * arcsin (√(2 / a)) := by
  have ha0 : 0 < a := by linarith
  have hd : ∀ v ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun v => √2 * arcsin (√(2 * v / a))) (1 / (√v * √(a - 2 * v))) v := by
    intro v hv
    have hv0 := hv.1
    have hw : 0 < a - 2 * v := by linarith [hv.2]
    have hr : 0 < 2 * v / a := by positivity
    have hr1 : 2 * v / a < 1 := by
      rw [div_lt_one ha0]
      linarith
    have hs1 : √(2 * v / a) < 1 := by
      rw [sqrt_lt' one_pos, one_pow]
      exact hr1
    have h1 := (((hasDerivAt_id v).const_mul 2).div_const a).sqrt hr.ne'
    have h2 := ((hasDerivAt_arcsin (x := √(2 * v / a))
      (by linarith [sqrt_nonneg (2 * v / a)]) hs1.ne).comp v h1).const_mul √2
    refine h2.congr_deriv ?_
    have e1 : √(1 - √(2 * v / a) ^ 2) = √(a - 2 * v) / √a := by
      rw [sq_sqrt hr.le, ← sqrt_div hw.le]
      congr 1
      field_simp
    have e2 : √(2 * v / a) = √2 * √v / √a := by
      rw [sqrt_div (by positivity), sqrt_mul zero_le_two]
    have hsa : √a * √a = a := mul_self_sqrt ha0.le
    have h1' : √v ≠ 0 := (sqrt_pos.2 hv0).ne'
    have h2' : √(a - 2 * v) ≠ 0 := (sqrt_pos.2 hw).ne'
    have h3' : √a ≠ 0 := (sqrt_pos.2 ha0).ne'
    have h4' : √2 ≠ 0 := (sqrt_pos.2 two_pos).ne'
    simp only [id]
    rw [e1, e2]
    field_simp
    linear_combination hsa
  have hc : ContinuousOn (fun v => √2 * arcsin (√(2 * v / a))) (Icc 0 1) :=
    (continuous_const.mul (continuous_arcsin.comp (by fun_prop))).continuousOn
  rw [integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hd]
  · simp
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact integrableOn_deriv_of_nonneg hc hd fun v _ => by positivity

theorem integral_inv_sqrt_mul_rpow (ha : 2 < a) :
    ∫ v in (0 : ℝ)..1, 1 / (√v * ((a - 2 * v) * √(a - 2 * v))) = 2 / (a * √(a - 2)) := by
  have ha0 : 0 < a := by linarith
  have hd : ∀ v ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun v => 2 / a * (√v / √(a - 2 * v)))
        (1 / (√v * ((a - 2 * v) * √(a - 2 * v)))) v := by
    intro v hv
    have hv0 := hv.1
    have hw : 0 < a - 2 * v := by linarith [hv.2]
    have h1' : √v ≠ 0 := (sqrt_pos.2 hv0).ne'
    have h2' : √(a - 2 * v) ≠ 0 := (sqrt_pos.2 hw).ne'
    have h := (((hasDerivAt_sqrt hv0.ne').div
      ((((hasDerivAt_id v).const_mul 2).const_sub a).sqrt hw.ne') h2')).const_mul (2 / a)
    refine h.congr_deriv ?_
    have hsv : √v ^ 2 = v := sq_sqrt hv0.le
    have hsw : √(a - 2 * v) ^ 2 = a - 2 * v := sq_sqrt hw.le
    simp only [id]
    have hw' := hw.ne'
    have ha' := ha0.ne'
    field_simp
    rw [hsw, hsv]
    ring
  have hc : ContinuousOn (fun v => 2 / a * (√v / √(a - 2 * v))) (Icc 0 1) := by
    refine continuousOn_const.mul (continuous_sqrt.continuousOn.div
      (by fun_prop : Continuous fun v => √(a - 2 * v)).continuousOn fun v hv => ?_)
    exact (sqrt_pos.2 (by linarith [hv.2])).ne'
  rw [integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hd]
  · simp only [mul_one, sqrt_one, mul_zero, sub_zero, sqrt_zero, zero_div]
    have h : √(a - 2) ≠ 0 := (sqrt_pos.2 (by linarith)).ne'
    field_simp
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine integrableOn_deriv_of_nonneg hc hd fun v hv => ?_
    have : 0 ≤ a - 2 * v := by linarith [hv.2]
    positivity

end PhysicsMath.Mathematics
