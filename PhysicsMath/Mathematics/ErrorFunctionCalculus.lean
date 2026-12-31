module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.ErrorFunction

/-!
# Calculus of the error function

Derivative and limits of `erf`. Pure analysis; no physical assumption is used.

## Main results
- `hasDerivAt_erf`: `erf' x = (2/√π) e^{-x²}`
- `erf_zero`, `continuous_erf`, `tendsto_erf_atTop`
- `hasDerivAt_div_sqrt_time`, `tendsto_erf_div_sqrt_time`: the variable `x/√(4Dt)` of diffusion
-/

@[expose] public section

open Real MeasureTheory Filter intervalIntegral
open scoped Topology

namespace PhysicsMath.Mathematics

/-- `erf 0 = 0`. -/
theorem erf_zero : erf 0 = 0 := by simp [erf]

/-- `erf' x = (2/√π) e^{-x²}`. -/
theorem hasDerivAt_erf (x : ℝ) : HasDerivAt erf (2 / √π * exp (-x ^ 2)) x := by
  have h : Continuous fun t : ℝ => exp (-t ^ 2) := by fun_prop
  exact (h.integral_hasStrictDerivAt 0 x).hasDerivAt.const_mul (2 / √π)

/-- `erf` is continuous. -/
theorem continuous_erf : Continuous erf :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_erf x).continuousAt

/-- `erf x → 1` for `x → ∞`. -/
theorem tendsto_erf_atTop : Tendsto erf atTop (𝓝 1) := by
  have hi : IntegrableOn (fun t : ℝ => exp (-t ^ 2)) (Set.Ioi 0) := by
    simpa using (integrable_exp_neg_mul_sq one_pos).integrableOn
  have h := (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id).const_mul (2 / √π)
  have e : ∫ t in Set.Ioi (0 : ℝ), exp (-t ^ 2) = √π / 2 := by
    simpa using integral_gaussian_Ioi 1
  have e1 : 2 / √π * (√π / 2) = 1 := by
    have : √π ≠ 0 := (sqrt_pos.2 pi_pos).ne'
    field_simp
  rw [e, e1] at h
  exact h

/-- The derivative of the similarity variable `x/√(4Dt)` of diffusion with respect to the time. -/
theorem hasDerivAt_div_sqrt_time {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun t => x / √(4 * D * t)) (-(x / √(4 * D * t)) / (2 * t)) t := by
  have h4 : 0 < 4 * D * t := by positivity
  have hs : √(4 * D * t) ≠ 0 := (sqrt_pos.2 h4).ne'
  refine ((hasDerivAt_const t x).div (((hasDerivAt_id t).const_mul (4 * D)).sqrt h4.ne')
    hs).congr_deriv ?_
  have e : √(4 * D * t) ^ 2 = 4 * D * t := sq_sqrt h4.le
  have := ht.ne'
  simp only [id_eq]
  field_simp
  rw [e]
  ring

/-- At early times `erf (x/√(4Dt)) → 1` for `x > 0`. -/
theorem tendsto_erf_div_sqrt_time {D x : ℝ} (hD : 0 < D) (hx : 0 < x) :
    Tendsto (fun t => erf (x / √(4 * D * t))) (𝓝[>] 0) (𝓝 1) := by
  have h0 : Tendsto (fun t => √(4 * D * t)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun t => √(4 * D * t) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sqrt_pos.2 (mul_pos (mul_pos four_pos hD) ht)
  exact tendsto_erf_atTop.comp ((tendsto_inv_nhdsGT_zero.comp h0).const_mul_atTop hx)

end PhysicsMath.Mathematics
