module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Gamma

/-!
# The integrals of a power times a decaying exponential

`∫₀^∞ rⁿ e^{-a r} dr = n!/a^{n+1}`. Pure mathematics; no physical assumption is used.

## Main results
- `integral_Ioi_pow_mul_exp_neg`, `integrableOn_pow_mul_exp_neg`
- `integrableOn_exp_div_pow`: negative powers, away from zero
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open MeasureTheory Set

/-- `∫₀^∞ rⁿ e^{-a r} dr = n!/a^{n+1}`. -/
theorem integral_Ioi_pow_mul_exp_neg {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∫ r in Ioi (0 : ℝ), r ^ n * Real.exp (-(a * r)) = n.factorial / a ^ (n + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := n + 1) (by positivity) ha
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial] at h
  simp only [Real.rpow_natCast] at h
  rw [h, ← Nat.cast_add_one, Real.rpow_natCast, one_div, inv_pow, inv_mul_eq_div]

theorem integrableOn_pow_mul_exp_neg {a : ℝ} (ha : 0 < a) (n : ℕ) :
    IntegrableOn (fun r : ℝ => r ^ n * Real.exp (-(a * r))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := n) (b := a)
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) one_pos ha
  refine h.congr_fun (fun r _ => ?_) measurableSet_Ioi
  dsimp only
  rw [Real.rpow_natCast, Real.rpow_one, neg_mul]

/-- `s⁻ᵏ e^(-As)` with `A ≥ 0`, `k ≥ 2` is integrable away from zero. -/
theorem integrableOn_exp_div_pow {ε : ℝ} (hε : 0 < ε) {A : ℝ} (hA : 0 ≤ A) {k : ℕ}
    (hk : 2 ≤ k) : IntegrableOn (fun s : ℝ => (s ^ k)⁻¹ * Real.exp (-(A * s))) (Ioi ε) := by
  have h : IntegrableOn (fun s : ℝ => s ^ (-(k : ℝ))) (Ioi ε) := by
    refine integrableOn_Ioi_rpow_of_lt (neg_lt_neg ?_) hε
    exact_mod_cast hk
  refine h.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : ε < s)
  have hs0 : 0 < s := hε.trans hs
  rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 (pow_nonneg hs0.le _)) (Real.exp_pos _).le),
    Real.rpow_neg hs0.le, Real.rpow_natCast]
  exact mul_le_of_le_one_right (inv_nonneg.2 (pow_nonneg hs0.le _))
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hA hs0.le)))

end PhysicsMath.Mathematics
