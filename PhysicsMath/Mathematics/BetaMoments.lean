module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# The moments of `x (1 - x)`

`∫₀¹ (x (1-x))ᵏ dx = (k!)²/(2k+1)!`, Euler's beta integral at equal natural arguments. Pure
mathematics; no physical assumption is used.

## Main results
- `integral_mul_one_sub_pow_self`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Complex MeasureTheory
open scoped Nat

/-- **`∫₀¹ (x (1-x))ᵏ dx = (k!)²/(2k+1)!`.** -/
theorem integral_mul_one_sub_pow_self (k : ℕ) :
    ∫ x in (0 : ℝ)..1, (x * (1 - x)) ^ k = (k ! : ℝ) ^ 2 / (2 * k + 1)! := by
  have hk : 0 < ((k : ℂ) + 1).re := by
    rw [add_re, natCast_re, one_re]
    positivity
  have h := Gamma_mul_Gamma_eq_betaIntegral hk hk
  have e : betaIntegral (k + 1) (k + 1)
      = ((∫ x in (0 : ℝ)..1, (x * (1 - x)) ^ k : ℝ) : ℂ) := by
    rw [betaIntegral, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [add_sub_cancel_right, cpow_natCast]
    push_cast
    rw [mul_pow]
  have e2 : (k : ℂ) + 1 + ((k : ℂ) + 1) = ((2 * k + 1 : ℕ) : ℂ) + 1 := by
    push_cast
    ring
  rw [e2, Gamma_nat_eq_factorial, Gamma_nat_eq_factorial, e] at h
  have hf : ((2 * k + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [eq_div_iff hf, mul_comm, sq]
  exact_mod_cast h.symm

end PhysicsMath.Mathematics
