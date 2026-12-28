module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# The signs of the real parts of the roots of `λ² - τλ + δ`

For the characteristic polynomial of a real `2 × 2` matrix, with trace `τ` and determinant `δ`.
Pure algebra; no physical assumption is used.

## Main results
- `exists_root_re_pos_iff`: a root has a positive real part iff `0 < τ` or `δ < 0`
- `forall_root_re_neg_iff`: all roots have negative real parts iff `τ < 0` and `0 < δ`
-/

@[expose] public section

open Complex

namespace PhysicsMath.Mathematics

variable {τ δ : ℝ}

private theorem root_of_disc_nonneg (h : 0 ≤ τ ^ 2 - 4 * δ) :
    (((τ + √(τ ^ 2 - 4 * δ)) / 2 : ℝ) : ℂ) ^ 2
      - τ * (((τ + √(τ ^ 2 - 4 * δ)) / 2 : ℝ) : ℂ) + δ = 0 := by
  have h2 := Real.sq_sqrt h
  have : ((τ + √(τ ^ 2 - 4 * δ)) / 2) ^ 2 - τ * ((τ + √(τ ^ 2 - 4 * δ)) / 2) + δ = 0 := by
    linear_combination h2 / 4
  exact_mod_cast this

/-- A root of `λ² - τλ + δ` has a positive real part exactly if `τ > 0` or `δ < 0`. -/
theorem exists_root_re_pos_iff :
    (∃ z : ℂ, z ^ 2 - τ * z + δ = 0 ∧ 0 < z.re) ↔ 0 < τ ∨ δ < 0 := by
  constructor
  · rintro ⟨z, hz, hre⟩
    have h1 := congrArg Complex.re hz
    have h2 := congrArg Complex.im hz
    simp only [sq, add_re, sub_re, mul_re, ofReal_re, ofReal_im, zero_re, zero_mul,
      sub_zero] at h1
    simp only [sq, add_im, sub_im, mul_im, ofReal_re, ofReal_im, zero_im, zero_mul,
      add_zero] at h2
    by_contra h
    rw [not_or, not_lt, not_lt] at h
    have h3 : z.im * (2 * z.re - τ) = 0 := by linear_combination h2
    have h4 : z.im = 0 := (mul_eq_zero.mp h3).resolve_right (by linarith [h.1])
    rw [h4] at h1
    nlinarith [h.1, h.2, mul_pos hre hre]
  · intro h
    by_cases hd : 0 ≤ τ ^ 2 - 4 * δ
    · refine ⟨_, root_of_disc_nonneg hd, ?_⟩
      rw [ofReal_re]
      rcases h with h | h
      · linarith [Real.sqrt_nonneg (τ ^ 2 - 4 * δ)]
      · have : |τ| < √(τ ^ 2 - 4 * δ) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
        linarith [neg_le_abs τ]
    · rw [not_le] at hd
      have hτ : 0 < τ := h.resolve_right fun h' => by nlinarith [sq_nonneg τ]
      set s := √(4 * δ - τ ^ 2) with hs
      have hs2 : s ^ 2 = 4 * δ - τ ^ 2 := Real.sq_sqrt (by linarith)
      refine ⟨((τ / 2 : ℝ) : ℂ) + ((s / 2 : ℝ) : ℂ) * I, ?_, ?_⟩
      · have hs2' : (s : ℂ) ^ 2 = 4 * δ - τ ^ 2 := by exact_mod_cast hs2
        push_cast
        linear_combination (s : ℂ) ^ 2 / 4 * I_sq - hs2' / 4
      · simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
          sub_self, add_zero]
        linarith

/-- All roots of `λ² - τλ + δ` have negative real parts exactly if `τ < 0` and `δ > 0`. -/
theorem forall_root_re_neg_iff :
    (∀ z : ℂ, z ^ 2 - τ * z + δ = 0 → z.re < 0) ↔ τ < 0 ∧ 0 < δ := by
  constructor
  · intro h
    have hτ : τ < 0 := by
      by_contra hτ
      rw [not_lt] at hτ
      by_cases hd : 0 ≤ τ ^ 2 - 4 * δ
      · have := h _ (root_of_disc_nonneg hd)
        rw [ofReal_re] at this
        linarith [Real.sqrt_nonneg (τ ^ 2 - 4 * δ)]
      · set s := √(4 * δ - τ ^ 2) with hs
        have hs2 : s ^ 2 = 4 * δ - τ ^ 2 := Real.sq_sqrt (by linarith [not_le.mp hd])
        have hs2' : (s : ℂ) ^ 2 = 4 * δ - τ ^ 2 := by exact_mod_cast hs2
        have := h (((τ / 2 : ℝ) : ℂ) + ((s / 2 : ℝ) : ℂ) * I) (by
          push_cast
          linear_combination (s : ℂ) ^ 2 / 4 * I_sq - hs2' / 4)
        simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
          sub_self, add_zero] at this
        linarith
    refine ⟨hτ, ?_⟩
    by_contra hδ
    rw [not_lt] at hδ
    have hd : 0 ≤ τ ^ 2 - 4 * δ := by nlinarith [sq_nonneg τ]
    have := h _ (root_of_disc_nonneg hd)
    rw [ofReal_re] at this
    have h1 : |τ| ≤ √(τ ^ 2 - 4 * δ) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith [neg_le_abs τ]
  · rintro ⟨hτ, hδ⟩ z hz
    by_contra hre
    rw [not_lt] at hre
    have h1 := congrArg Complex.re hz
    have h2 := congrArg Complex.im hz
    simp only [sq, add_re, sub_re, mul_re, ofReal_re, ofReal_im, zero_re, zero_mul,
      sub_zero] at h1
    simp only [sq, add_im, sub_im, mul_im, ofReal_re, ofReal_im, zero_im, zero_mul,
      add_zero] at h2
    have h3 : z.im * (2 * z.re - τ) = 0 := by linear_combination h2
    have h4 : z.im = 0 := (mul_eq_zero.mp h3).resolve_right (by linarith)
    rw [h4] at h1
    nlinarith [mul_nonneg hre hre, mul_nonneg hre (neg_nonneg.mpr hτ.le)]

end PhysicsMath.Mathematics
