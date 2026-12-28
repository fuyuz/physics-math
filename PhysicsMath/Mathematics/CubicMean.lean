module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Means of a function over balls

For a continuous function `f` on `[0, R]`, the integral `F(r) = ∫₀^r s² f(s) ds` is a third of
`r³` times the mean of the radial function `f(|x|)` over the ball of radius `r`. If `f` does not
increase, then neither does the mean. Pure mathematics; no physical assumption is used.

## Main results
- `hasDerivAt_integral_sq_mul`, `continuousOn_integral_sq_mul`: `F' = r² f`
- `mul_le_integral_sq_mul`, `integral_sq_mul_le`: `f(r) r³/3 ≤ F(r) ≤ f(0) r³/3`
- `antitoneOn_integral_sq_mul_div_cube`: `F(r)/r³` does not increase
-/

@[expose] public section

open Set MeasureTheory intervalIntegral

namespace PhysicsMath.Mathematics

variable {f : ℝ → ℝ} {R r : ℝ}

theorem intervalIntegrable_sq_mul (hf : ContinuousOn f (Icc 0 R)) (hr : r ∈ Icc 0 R) :
    IntervalIntegrable (fun s => s ^ 2 * f s) volume 0 r := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hr.1]
  exact ((continuous_pow 2).continuousOn.mul hf).mono (Icc_subset_Icc le_rfl hr.2)

theorem hasDerivAt_integral_sq_mul (hf : ContinuousOn f (Icc 0 R)) (hr : r ∈ Ioo 0 R) :
    HasDerivAt (fun r => ∫ s in (0 : ℝ)..r, s ^ 2 * f s) (r ^ 2 * f r) r := by
  have hc : ContinuousOn (fun s => s ^ 2 * f s) (Ioo 0 R) :=
    (continuous_pow 2).continuousOn.mul (hf.mono Ioo_subset_Icc_self)
  exact integral_hasDerivAt_right (intervalIntegrable_sq_mul hf (Ioo_subset_Icc_self hr))
    (hc.stronglyMeasurableAtFilter isOpen_Ioo r hr) (hc.continuousAt (isOpen_Ioo.mem_nhds hr))

theorem continuousOn_integral_sq_mul (hf : ContinuousOn f (Icc 0 R)) (hR : 0 ≤ R) :
    ContinuousOn (fun r => ∫ s in (0 : ℝ)..r, s ^ 2 * f s) (Icc 0 R) := by
  have h := continuousOn_primitive_interval' (intervalIntegrable_sq_mul hf (right_mem_Icc.2 hR))
    left_mem_uIcc
  rwa [uIcc_of_le hR] at h

private theorem integral_sq_mul_const (c r : ℝ) :
    ∫ s in (0 : ℝ)..r, s ^ 2 * c = c * r ^ 3 / 3 := by
  rw [intervalIntegral.integral_mul_const, integral_pow]
  push_cast
  ring

/-- `f(r) r³/3 ≤ ∫₀^r s² f` for a function that does not increase. -/
theorem mul_le_integral_sq_mul (hf : ContinuousOn f (Icc 0 R)) (ha : AntitoneOn f (Icc 0 R))
    (hr : r ∈ Icc 0 R) : f r * r ^ 3 / 3 ≤ ∫ s in (0 : ℝ)..r, s ^ 2 * f s := by
  rw [← integral_sq_mul_const]
  exact integral_mono_on hr.1 (Continuous.intervalIntegrable (by fun_prop) _ _)
    (intervalIntegrable_sq_mul hf hr) fun s hs =>
      mul_le_mul_of_nonneg_left (ha ⟨hs.1, hs.2.trans hr.2⟩ hr hs.2) (sq_nonneg s)

/-- `∫₀^r s² f ≤ f(0) r³/3` for a function that does not increase. -/
theorem integral_sq_mul_le (hf : ContinuousOn f (Icc 0 R)) (ha : AntitoneOn f (Icc 0 R))
    (hr : r ∈ Icc 0 R) : ∫ s in (0 : ℝ)..r, s ^ 2 * f s ≤ f 0 * r ^ 3 / 3 := by
  rw [← integral_sq_mul_const]
  exact integral_mono_on hr.1 (intervalIntegrable_sq_mul hf hr)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs =>
      mul_le_mul_of_nonneg_left (ha (left_mem_Icc.2 (hr.1.trans hr.2)) ⟨hs.1, hs.2.trans hr.2⟩ hs.1)
        (sq_nonneg s)

/-- The mean over a ball of a radial function that does not increase does not increase with the
radius. -/
theorem antitoneOn_integral_sq_mul_div_cube (hf : ContinuousOn f (Icc 0 R))
    (ha : AntitoneOn f (Icc 0 R)) :
    AntitoneOn (fun r => (∫ s in (0 : ℝ)..r, s ^ 2 * f s) / r ^ 3) (Ioc 0 R) := by
  rcases le_or_gt R 0 with hR | hR
  · simp [Ioc_eq_empty hR.not_gt, AntitoneOn]
  have hd : ∀ r ∈ Ioo 0 R, HasDerivAt (fun r => (∫ s in (0 : ℝ)..r, s ^ 2 * f s) / r ^ 3)
      ((r ^ 2 * f r * r ^ 3 - (∫ s in (0 : ℝ)..r, s ^ 2 * f s) * (3 * r ^ 2)) / (r ^ 3) ^ 2)
      r := fun r hr => by
    refine ((hasDerivAt_integral_sq_mul hf hr).fun_div (hasDerivAt_pow 3 r)
      (pow_ne_zero 3 hr.1.ne')).congr_deriv ?_
    norm_num
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 R)
    (((continuousOn_integral_sq_mul hf hR.le).mono Ioc_subset_Icc_self).div
      (continuous_pow 3).continuousOn fun r hr => pow_ne_zero 3 hr.1.ne')
    (fun r hr => (hd r (by rwa [interior_Ioc] at hr)).hasDerivWithinAt) fun r hr => ?_
  rw [interior_Ioc] at hr
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  have h := mul_le_integral_sq_mul hf ha (Ioo_subset_Icc_self hr)
  have := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 3 * r ^ 2 by positivity)
  nlinarith

end PhysicsMath.Mathematics
