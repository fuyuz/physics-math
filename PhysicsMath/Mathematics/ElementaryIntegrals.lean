module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Elementary facts about integrals over intervals

Pure analysis; no physical assumption is used.

## Main results
- `eq_zero_of_integral_eq_zero`: a continuous function with vanishing integrals from `c` vanishes
  at `c`
- `integral_cos_two_pi_int`, `integral_sin_two_pi_int`: the integrals of the Fourier modes over a
  period
-/

@[expose] public section

open Real MeasureTheory Set intervalIntegral

namespace PhysicsMath.Mathematics

/-- A continuous function whose integrals from `c` to all `s > c` vanish is zero at `c`. -/
theorem eq_zero_of_integral_eq_zero {f : ℝ → ℝ} (hf : Continuous f) {c : ℝ}
    (h : ∀ s, c < s → ∫ x in c..s, f x = 0) : f c = 0 := by
  have h1 := ((hf.integral_hasStrictDerivAt c c).hasDerivAt).hasDerivWithinAt (s := Ici c)
  have h2 : HasDerivWithinAt (fun s => ∫ x in c..s, f x) 0 (Ici c) c := by
    refine (hasDerivWithinAt_const c (Ici c) (0 : ℝ)).congr (fun s (hs : c ≤ s) => ?_)
      intervalIntegral.integral_same
    rcases hs.eq_or_lt with rfl | hs
    exacts [intervalIntegral.integral_same, h s hs]
  exact (uniqueDiffWithinAt_Ici c).eq_deriv _ h1 h2

/-- `∫₀^L cos (2πjx/L) dx` is `L` for `j = 0` and vanishes for other integers `j`. -/
theorem integral_cos_two_pi_int {L : ℝ} (hL : L ≠ 0) (j : ℤ) :
    ∫ x in (0 : ℝ)..L, cos (2 * π * j / L * x) = if j = 0 then L else 0 := by
  split_ifs with hj
  · simp [hj]
  have hc : 2 * π * j / L ≠ 0 :=
    div_ne_zero (mul_ne_zero (by positivity) (Int.cast_ne_zero.2 hj)) hL
  have h : 2 * π * j / L * L = (2 * j : ℤ) * π := by
    rw [div_mul_cancel₀ _ hL]
    push_cast
    ring
  rw [integral_comp_mul_left (fun y => cos y) hc, integral_cos, mul_zero, h, sin_int_mul_pi,
    sin_zero, sub_self, smul_zero]

/-- `∫₀^L sin (2πjx/L) dx = 0` for every integer `j`. -/
theorem integral_sin_two_pi_int {L : ℝ} (hL : L ≠ 0) (j : ℤ) :
    ∫ x in (0 : ℝ)..L, sin (2 * π * j / L * x) = 0 := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  have hc : 2 * π * j / L ≠ 0 :=
    div_ne_zero (mul_ne_zero (by positivity) (Int.cast_ne_zero.2 hj)) hL
  have h : 2 * π * j / L * L = j * (2 * π) := by
    rw [div_mul_cancel₀ _ hL]
    ring
  rw [integral_comp_mul_left (fun y => sin y) hc, integral_sin, mul_zero, h, cos_int_mul_two_pi,
    cos_zero, sub_self, smul_zero]

end PhysicsMath.Mathematics
