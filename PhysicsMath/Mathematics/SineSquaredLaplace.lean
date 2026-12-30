module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The integral of `e^(-λ sin² q)` for large `λ`

`√λ ∫_0^(π/2) e^(-λ sin² q) dq → √π / 2`, and the integral over `[0, π]` is twice this one. Pure
analysis; no physical assumption is used.

## Main results
- `tendsto_sqrt_mul_integral_exp_neg_sin_sq`
- `integral_exp_neg_sin_sq_zero_pi`
-/

@[expose] public section

open MeasureTheory Set Filter Real
open scoped Topology

namespace PhysicsMath.Mathematics

/-- **The end of the interval**: `√λ ∫_0^(π/2) e^(-λ sin² q) dq → √π / 2`. -/
theorem tendsto_sqrt_mul_integral_exp_neg_sin_sq :
    Tendsto (fun l : ℝ => √l * ∫ q in (0 : ℝ)..(π / 2), exp (-(l * sin q ^ 2))) atTop
      (𝓝 (√π / 2)) := by
  set F : ℝ → ℝ → ℝ := fun l => (Ioc 0 (√l * (π / 2))).indicator
    fun s => exp (-(l * sin (s / √l) ^ 2)) with hF
  have hlim : Tendsto (fun l => ∫ s in Ioi 0, F l s) atTop
      (𝓝 (∫ s in Ioi 0, exp (-1 * s ^ 2))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s => exp (-(4 / π ^ 2) * s ^ 2)) (Eventually.of_forall fun l => ?_) ?_ ?_ ?_
    · exact (((by fun_prop : Continuous fun s => exp (-(l * sin (s / √l) ^ 2)))
        ).aestronglyMeasurable.indicator measurableSet_Ioc)
    · filter_upwards [eventually_gt_atTop 0] with l hl
      refine ae_of_all _ fun s => ?_
      rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ => (exp_pos _).le) _)]
      refine indicator_apply_le' (fun hs => exp_le_exp.2 ?_) fun _ => (exp_pos _).le
      have hsl : 0 < √l := sqrt_pos.2 hl
      have h1 : 0 ≤ s / √l := div_nonneg hs.1.le hsl.le
      have h2 : s / √l ≤ π / 2 := by
        rw [div_le_iff₀ hsl, mul_comm]
        exact hs.2
      have h3 := pow_le_pow_left₀ (mul_nonneg (by positivity) h1) (mul_le_sin h1 h2) 2
      have h4 := mul_le_mul_of_nonneg_left h3 hl.le
      have e : l * (2 / π * (s / √l)) ^ 2 = 4 / π ^ 2 * s ^ 2 := by
        rw [mul_pow, div_pow s, sq_sqrt hl.le]
        field_simp
        ring
      rw [e] at h4
      linarith
    · exact (integrable_exp_neg_mul_sq (by positivity)).integrableOn
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s (hs : 0 < s) => ?_)
      have hsl : Tendsto (fun l => √l) atTop atTop := tendsto_sqrt_atTop
      have hx : Tendsto (fun l => s / √l) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop hsl,
          (eventually_gt_atTop 0).mono fun l hl => (div_pos hs (sqrt_pos.2 hl)).ne'⟩
      have hsinc : Tendsto (fun x => sin x / x) (𝓝[≠] 0) (𝓝 1) := by
        have h := hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_sin 0)
        rw [cos_zero] at h
        refine h.congr fun x => ?_
        rw [slope_def_field, sin_zero, sub_zero, sub_zero]
      have h1 : Tendsto (fun l => exp (-(s ^ 2 * (sin (s / √l) / (s / √l)) ^ 2))) atTop
          (𝓝 (exp (-1 * s ^ 2))) := by
        have h := (((hsinc.comp hx).pow 2).const_mul (s ^ 2)).neg.rexp
        rwa [one_pow, mul_one, ← neg_one_mul] at h
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0,
        hsl.eventually_ge_atTop (s / (π / 2))] with l hl hl2
      have hsl0 : 0 < √l := sqrt_pos.2 hl
      have hmem : s ∈ Ioc 0 (√l * (π / 2)) := ⟨hs, (div_le_iff₀ (by positivity)).1 hl2⟩
      rw [hF]
      dsimp only
      rw [indicator_of_mem hmem, div_pow (sin _), div_pow s, sq_sqrt hl.le]
      congr 2
      have hs0 := hs.ne'
      have hl0 := hl.ne'
      field_simp
  have hval : ∫ s in Ioi 0, exp (-1 * s ^ 2) = √π / 2 := by
    rw [integral_gaussian_Ioi, div_one]
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with l hl
  have hsl : 0 < √l := sqrt_pos.2 hl
  have hend : 0 ≤ √l * (π / 2) := by positivity
  rw [hF]
  dsimp only
  rw [setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le hend,
    intervalIntegral.integral_comp_div (fun x => exp (-(l * sin x ^ 2))) hsl.ne', zero_div,
    mul_div_cancel_left₀ _ hsl.ne', smul_eq_mul]

/-- The integrand is symmetric about `π / 2`. -/
theorem integral_exp_neg_sin_sq_zero_pi (l : ℝ) :
    ∫ q in (0 : ℝ)..π, exp (-(l * sin q ^ 2))
      = 2 * ∫ q in (0 : ℝ)..(π / 2), exp (-(l * sin q ^ 2)) := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun q => exp (-(l * sin q ^ 2))) volume a b :=
    fun a b => (by fun_prop : Continuous fun q => exp (-(l * sin q ^ 2))).intervalIntegrable a b
  have h : ∫ q in (π / 2)..π, exp (-(l * sin q ^ 2))
      = ∫ q in (0 : ℝ)..(π / 2), exp (-(l * sin q ^ 2)) := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := π / 2)
      (fun q => exp (-(l * sin q ^ 2))) π
    simp only [sin_pi_sub, sub_zero, sub_half] at h
    exact h.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (π / 2)) (hi _ π), h, two_mul]

end PhysicsMath.Mathematics
