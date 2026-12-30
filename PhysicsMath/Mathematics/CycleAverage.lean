module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The average of a product of two oscillations over a period

Pure analysis; no physical assumption is used.

## Main definitions
- `cycleAverage ω f`: the average of `f` over `[0, 2π/ω]`

## Main results
- `cycleAverage_re_mul_re`: the average of `Re (z e^{-iωt}) Re (w e^{-iωt})` is `Re (z w̄)/2`
-/

@[expose] public section

open Complex MeasureTheory
open scoped ComplexConjugate

namespace PhysicsMath.Mathematics

/-- The average `(ω/2π) ∫₀^{2π/ω} f` over a period of the angular frequency `ω`. -/
noncomputable def cycleAverage (ω : ℝ) (f : ℝ → ℝ) : ℝ :=
  ω / (2 * Real.pi) * ∫ t in (0 : ℝ)..(2 * Real.pi / ω), f t

/-- The average of `Re (z e^{-iωt}) Re (w e^{-iωt})` over a period is `Re (z w̄)/2`. -/
theorem cycleAverage_re_mul_re {ω : ℝ} (hω : ω ≠ 0) (z w : ℂ) :
    cycleAverage ω (fun t => (z * exp (-(I * ω * t))).re * (w * exp (-(I * ω * t))).re)
      = (z * conj w).re / 2 := by
  set c : ℂ := -(2 * I * ω) with hc
  have hc0 : c ≠ 0 := by
    simp [hc, hω, I_ne_zero]
  have e : ∀ t : ℝ, (z * exp (-(I * ω * t))).re * (w * exp (-(I * ω * t))).re
      = (z * conj w).re / 2 + (z * w * exp (c * t)).re / 2 := by
    intro t
    have hsq : exp (c * t) = exp (-(I * ω * t)) * exp (-(I * ω * t)) := by
      rw [← exp_add, hc]
      ring_nf
    have hu : exp (-(I * ω * t)) * conj (exp (-(I * ω * t))) = 1 := by
      rw [← exp_conj, ← exp_add]
      simp
    have key : ∀ a b : ℂ, a.re * b.re = (a * conj b).re / 2 + (a * b).re / 2 := fun a b => by
      simp only [mul_re, conj_re, conj_im]
      ring
    rw [key, map_mul, hsq]
    congr 3
    · linear_combination (z * conj w) * hu
    · ring
  have hint : ∫ t in (0 : ℝ)..(2 * Real.pi / ω), (z * w * exp (c * t)).re = 0 := by
    have hci : IntervalIntegrable (fun t : ℝ => z * w * exp (c * t)) volume 0 (2 * Real.pi / ω) :=
      (by fun_prop : Continuous fun t : ℝ => z * w * exp (c * t)).intervalIntegrable _ _
    have h := reCLM.intervalIntegral_comp_comm hci
    simp only [reCLM_apply] at h
    rw [h, intervalIntegral.integral_const_mul, integral_exp_mul_complex hc0]
    have h1 : exp (c * ((2 * Real.pi / ω : ℝ) : ℂ)) = 1 := by
      have : c * ((2 * Real.pi / ω : ℝ) : ℂ) = ((-2 : ℤ) : ℂ) * (2 * Real.pi * I) := by
        have : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
        rw [hc]
        push_cast
        field_simp
      rw [this, exp_int_mul_two_pi_mul_I]
    rw [h1]
    simp
  have hi : IntervalIntegrable (fun t : ℝ => (z * w * exp (c * t)).re / 2) volume 0
      (2 * Real.pi / ω) :=
    (by fun_prop : Continuous fun t : ℝ => (z * w * exp (c * t)).re / 2).intervalIntegrable _ _
  simp only [cycleAverage, e]
  rw [intervalIntegral.integral_add intervalIntegrable_const hi, intervalIntegral.integral_div
    (f := fun t : ℝ => (z * w * exp (c * t)).re), hint, intervalIntegral.integral_const]
  have := Real.pi_ne_zero
  simp only [sub_zero, zero_div, add_zero, smul_eq_mul]
  field_simp

end PhysicsMath.Mathematics
