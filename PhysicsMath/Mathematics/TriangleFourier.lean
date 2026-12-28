module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Fourier integral of the triangle

`∫_{-Λ}^{Λ} (Λ - |x|) e^{-ixk} dx = 2 (1 - cos Λk) / k²`. Pure analysis; no physical assumption
is used.

## Main results
- `integral_triangle_mul_exp`
-/

@[expose] public section

open MeasureTheory Complex Set

namespace PhysicsMath.Mathematics

variable {Λ : ℝ}

/-- The Fourier integral of the triangle. -/
theorem integral_triangle_mul_exp (hΛ : 0 ≤ Λ) {k : ℝ} (hk : k ≠ 0) :
    ∫ x in (-Λ)..Λ, ((Λ - |x| : ℝ) : ℂ) * cexp ((-(x * k) : ℝ) * I)
      = ((2 * (1 - Real.cos (Λ * k)) / k ^ 2 : ℝ) : ℂ) := by
  set F : ℝ → ℂ := fun x => ((Λ - |x| : ℝ) : ℂ) * cexp ((-(x * k) : ℝ) * I) with hF
  have hFc : Continuous F := by fun_prop
  have hcos : ∫ x in (0 : ℝ)..Λ, (Λ - x) * Real.cos (x * k)
      = (1 - Real.cos (Λ * k)) / k ^ 2 := by
    have hd : ∀ x, HasDerivAt
        (fun x => (Λ - x) * Real.sin (x * k) / k - Real.cos (x * k) / k ^ 2)
        ((Λ - x) * Real.cos (x * k)) x := by
      intro x
      have h1 : HasDerivAt (fun x => x * k) k x := by
        simpa using (hasDerivAt_id x).mul_const k
      refine (((((hasDerivAt_id x).const_sub Λ).mul h1.sin).div_const k).sub
        (h1.cos.div_const (k ^ 2))).congr_deriv ?_
      simp only [id]
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    rw [sub_self, zero_mul, zero_div, zero_mul, Real.sin_zero, Real.cos_zero, mul_zero,
      zero_div]
    ring
  have hneg : ∫ x in (-Λ)..0, F x = ∫ x in (0 : ℝ)..Λ, F (-x) := by
    rw [intervalIntegral.integral_comp_neg, neg_zero]
  have hF' : Continuous fun x => F (-x) := hFc.comp continuous_neg
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hFc.intervalIntegrable _ _) (hFc.intervalIntegrable _ _), hneg,
    ← intervalIntegral.integral_add (hF'.intervalIntegrable _ _) (hFc.intervalIntegrable _ _),
    mul_div_assoc, ← hcos, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hΛ] at hx
  simp only [hF, abs_neg, abs_of_nonneg hx.1]
  have h2 : cexp ((-(-x * k) : ℝ) * I) + cexp ((-(x * k) : ℝ) * I)
      = 2 * ((Real.cos (x * k) : ℝ) : ℂ) := by
    rw [ofReal_cos, two_cos]
    congr 2
    · push_cast
      ring
    · push_cast
      ring
  rw [← mul_add, h2]
  push_cast
  ring

end PhysicsMath.Mathematics
