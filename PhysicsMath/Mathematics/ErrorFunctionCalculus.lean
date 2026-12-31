module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.ErrorFunction

/-!
# Calculus of the error function

Derivative and limits of `erf`. Pure analysis; no physical assumption is used.

## Main results
- `hasDerivAt_erf`: `erf' x = (2/√π) e^{-x²}`
- `erf_zero`, `continuous_erf`, `tendsto_erf_atTop`
-/

@[expose] public section

open Real MeasureTheory Filter intervalIntegral
open scoped Topology

namespace PhysicsMath.Mathematics

theorem erf_zero : erf 0 = 0 := by simp [erf]

theorem hasDerivAt_erf (x : ℝ) : HasDerivAt erf (2 / √π * exp (-x ^ 2)) x := by
  have h : Continuous fun t : ℝ => exp (-t ^ 2) := by fun_prop
  exact (h.integral_hasStrictDerivAt 0 x).hasDerivAt.const_mul (2 / √π)

theorem continuous_erf : Continuous erf :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_erf x).continuousAt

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

end PhysicsMath.Mathematics
