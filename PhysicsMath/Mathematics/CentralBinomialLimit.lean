module

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Data.Nat.Choose.Central

/-!
# The central binomial coefficient for large `n`

`C(2n, n) / 4 ^ n` behaves like `1 / √(π n)`. Pure mathematics; no physical assumption is used.

## Main results
- `tendsto_sqrt_mul_centralBinom_div_four_pow`
-/

@[expose] public section

open Filter Real Stirling
open scoped Topology Nat

namespace PhysicsMath.Mathematics

/-- `√(π n) C(2n, n) / 4 ^ n` tends to `1`. -/
theorem tendsto_sqrt_mul_centralBinom_div_four_pow :
    Tendsto (fun n : ℕ => √(π * n) * n.centralBinom / 4 ^ n) atTop (𝓝 1) := by
  have h2 : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id
  have hpi : √π ≠ 0 := (sqrt_pos.2 pi_pos).ne'
  have h := ((tendsto_stirlingSeq_sqrt_pi.comp h2).div (tendsto_stirlingSeq_sqrt_pi.pow 2)
    (pow_ne_zero 2 hpi)).const_mul (√π)
  have e : √π * (√π / √π ^ 2) = 1 := by
    field_simp
  rw [e] at h
  refine h.congr' ((eventually_gt_atTop 0).mono fun n hn => ?_)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : (n.centralBinom : ℝ) = (2 * n)! / (n ! : ℝ) ^ 2 := by
    rw [eq_div_iff (by positivity), Nat.centralBinom_eq_two_mul_choose, sq, ← mul_assoc]
    have := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)
    rw [show 2 * n - n = n by omega] at this
    exact_mod_cast this
  have hs : √(2 * ((2 * n : ℕ) : ℝ)) = 2 * √n := by
    rw [Nat.cast_mul, Nat.cast_two, ← mul_assoc, sqrt_mul (by norm_num),
      show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
  have hsn : √(2 * (n : ℝ)) ^ 2 = 2 * n := sq_sqrt (by positivity)
  have hp : (((2 * n : ℕ) : ℝ) / exp 1) ^ (2 * n) = 4 ^ n * (((n : ℝ) / exp 1) ^ n) ^ 2 := by
    rw [Nat.cast_mul, Nat.cast_two, mul_div_assoc, mul_pow, pow_mul,
      show (2 : ℝ) ^ 2 = 4 by norm_num, pow_mul' _ 2 n]
  simp only [Function.comp_apply, Pi.div_apply, stirlingSeq]
  rw [hs, hp, hc, sqrt_mul pi_pos.le, div_pow ((n ! : ℕ) : ℝ), mul_pow (√(2 * (n : ℝ))), hsn]
  have hsq : √(n : ℝ) ^ 2 = n := sq_sqrt hn'.le
  have h0 : √(n : ℝ) ≠ 0 := (sqrt_pos.2 hn').ne'
  have hq : (((n : ℝ) / exp 1) ^ n) ≠ 0 := by positivity
  field_simp
  rw [hsq]

end PhysicsMath.Mathematics
