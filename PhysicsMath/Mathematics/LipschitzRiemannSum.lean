module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The error of a Riemann sum of a Lipschitz function

For `|f s - f t| ≤ L |s - t|` the sum over `n` intervals of length `h` with the values at the left
ends differs from the integral by at most `n L h²`. Pure mathematics; no physical assumption is
used.

## Main results
- `abs_riemannSum_sub_integral_le`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Finset intervalIntegral

/-- **The error of a left Riemann sum** of a Lipschitz function. -/
theorem abs_riemannSum_sub_integral_le {f : ℝ → ℝ} {L h : ℝ} (hL : 0 ≤ L) (hh : 0 ≤ h)
    (hf : ∀ s t, |f s - f t| ≤ L * |s - t|) (n : ℕ) :
    |h * ∑ j ∈ range n, f (j * h) - ∫ t in (0 : ℝ)..n * h, f t| ≤ n * (L * h ^ 2) := by
  have hc : Continuous f := by
    refine (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun s t => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hL]
    exact hf s t
  have hint : ∀ a b : ℝ, IntervalIntegrable f MeasureTheory.volume a b :=
    fun a b => hc.intervalIntegrable a b
  have hsum := sum_integral_adjacent_intervals (f := f) (μ := MeasureTheory.volume)
    (a := fun j : ℕ => j * h) (n := n) fun k _ => hint _ _
  rw [Nat.cast_zero, zero_mul] at hsum
  have hterm : ∀ j : ℕ, |h * f (j * h) - ∫ t in (j : ℝ) * h..((j + 1 : ℕ) : ℝ) * h, f t|
      ≤ L * h ^ 2 := by
    intro j
    have hlen : ((j + 1 : ℕ) : ℝ) * h - j * h = h := by
      push_cast
      ring
    have hconst : h * f (j * h)
        = ∫ _ in (j : ℝ) * h..((j + 1 : ℕ) : ℝ) * h, f (j * h) := by
      rw [integral_const, hlen, smul_eq_mul]
    rw [hconst, ← integral_sub intervalIntegrable_const (hint _ _), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := L * h) fun t ht => ?_).trans_eq ?_
    · have hle : (j : ℝ) * h ≤ ((j + 1 : ℕ) : ℝ) * h := by linarith
      rw [Set.uIoc_of_le hle] at ht
      rw [Real.norm_eq_abs]
      refine (hf _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
      rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.1])]
      linarith [ht.2]
    · rw [hlen, abs_of_nonneg hh]
      ring
  rw [← hsum, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => hterm j).trans_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]

end PhysicsMath.Mathematics
