module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The sum of at most six numbers with a bounded product

Let `∏ (1 + w j²) ≤ C⁶` for at most six real numbers `w j`, with `1 ≤ C ≤ 2`. Then
`∑ w j ≤ 4.2 C`. As a consequence, if `∏ (λ + ν j) = ∏ ν j` with at most six numbers `ν j > 0` and
`0 ≤ -Re λ ≤ Im λ`, then `Im λ ∑ 1/ν j ≤ 7.2`. Pure mathematics; no physical assumption is used.

## Main results
- `sum_le_of_prod_one_add_sq_le`
- `im_mul_sum_inv_le_of_card_le_six`
-/

@[expose] public section

open Finset Real

namespace PhysicsMath.Mathematics

/-- `log (1 + u) ≥ u log 2` for `0 ≤ u ≤ 1`. -/
theorem mul_log_two_le_log_one_add {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    u * log 2 ≤ log (1 + u) := by
  have h := rpow_one_add_le_one_add_mul_self (s := 1) (by norm_num) h0 h1
  rw [mul_one, one_add_one_eq_two] at h
  rw [← log_rpow two_pos]
  exact log_le_log (rpow_pos_of_pos two_pos _) h

/-- A linear bound by the logarithm of `1 + w²`. -/
private theorem le_log_one_add_sq {w : ℝ} (hw : w ≤ 4.9) : w ≤ 0.3 + 1.5 * log (1 + w ^ 2) := by
  have h2 := log_two_gt_d9
  rcases le_total w 1 with h | h
  · have h3 := one_sub_inv_le_log_of_pos (show 0 < 1 + w ^ 2 by positivity)
    have h4 : w ≤ 0.3 + 1.5 * (1 - (1 + w ^ 2)⁻¹) := by
      have h5 : 0 < 1 + w ^ 2 := by positivity
      have h6 : 0.3 + 1.5 * (1 - (1 + w ^ 2)⁻¹) - w
          = (0.3 - w + 1.8 * w ^ 2 - w ^ 3) / (1 + w ^ 2) := by
        field_simp
        ring
      refine sub_nonneg.1 (h6 ▸ div_nonneg ?_ h5.le)
      nlinarith [sq_nonneg (w - 0.5), mul_nonneg (sub_nonneg.2 h) (sq_nonneg w),
        mul_nonneg (sub_nonneg.2 h) (sq_nonneg (w - 0.5))]
    linarith
  have hw0 : 0 < w := by linarith
  rcases le_total w 2 with h3 | h3
  · have h4 := mul_log_two_le_log_one_add (u := w - 1) (by linarith) (by linarith)
    have h5 : log (2 * w) ≤ log (1 + w ^ 2) :=
      log_le_log (by positivity) (by nlinarith [sq_nonneg (w - 1)])
    rw [log_mul two_ne_zero hw0.ne'] at h5
    rw [add_sub_cancel] at h4
    nlinarith
  have h5 : 2 * log w ≤ log (1 + w ^ 2) := by
    have := log_le_log (by positivity : 0 < w ^ 2) (by linarith : w ^ 2 ≤ 1 + w ^ 2)
    rwa [log_pow, Nat.cast_ofNat] at this
  rcases le_total w 4 with h6 | h6
  · have h4 := mul_log_two_le_log_one_add (u := w / 2 - 1) (by linarith) (by linarith)
    rw [add_sub_cancel, log_div hw0.ne' two_ne_zero] at h4
    nlinarith
  · have h4 := mul_log_two_le_log_one_add (u := w / 4 - 1) (by linarith) (by linarith)
    have h7 : log 4 = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow, Nat.cast_ofNat]
    rw [add_sub_cancel, log_div hw0.ne' four_ne_zero, h7] at h4
    nlinarith

/-- `1 + ∑ x j ≤ ∏ (1 + x j)` for nonnegative numbers. -/
private theorem one_add_sum_le {ι : Type*} (s : Finset ι) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    1 + ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 + x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have h1 := hx a
    have h2 : 0 ≤ ∑ i ∈ s, x i := sum_nonneg fun i _ => hx i
    nlinarith

private theorem quartic_pos {w : ℝ} (h1 : 4.9 ≤ w) (h2 : w ≤ 8) :
    0 ≤ (1 + w ^ 2) * (8.4 - w) ^ 2 - 5 * (63 - w ^ 2) := by
  rcases le_total w 7 with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h), sq_nonneg (w ^ 2 - 8.4 * w + 10),
      mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h)) (sq_nonneg w)]
  · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h2), sq_nonneg (w ^ 2 - 8.4 * w + 2.5),
      sq_nonneg (w - 7.5), sq_nonneg (w ^ 2 - 8.4 * w + 2.5 + 2 * (w - 7.5))]

private theorem quartic_pos' {w : ℝ} (h1 : 4.9 ≤ w) (h2 : w ≤ 8) :
    0 ≤ (1 + w ^ 2) * (8.4 - w) ^ 2 - 5 * (63 - w ^ 2)
      - 0.3 * (8.4 * (1 + w ^ 2) * (8.4 - w) - 660) := by
  have h3 : 0 ≤ (w - 4.9) * (8 - w) := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)
  nlinarith [sq_nonneg (w ^ 2 - 8.4 * w + 10), sq_nonneg (w - 7), sq_nonneg (w ^ 2 - 7 * w),
    mul_nonneg h3 (sq_nonneg w)]

/-- The inequality between two numbers that is needed if one of the `w j` is large. -/
private theorem large_case {C w T P : ℝ} (hC1 : 1 ≤ C) (hC2 : C ≤ 2) (hw : 4.9 ≤ w)
    (hP1 : 1 ≤ P) (hP : (1 + w ^ 2) * P ≤ C ^ 6) (hT : T ^ 2 ≤ 5 * (P - 1)) :
    w + T ≤ 4.2 * C := by
  have hw1 : 1 + w ^ 2 ≤ C ^ 6 := (le_mul_of_one_le_right (by positivity) hP1).trans hP
  have hC0 : 0 < C := by linarith
  have hwC : w ≤ C ^ 3 := by
    refine (pow_le_pow_iff_left₀ (by linarith) (by positivity) two_ne_zero).1 ?_
    have h1 : (C ^ 3) ^ 2 = C ^ 6 := by ring
    linarith
  have hC3 : C ^ 3 ≤ 4 * C := by
    have : C ^ 2 ≤ 4 := by nlinarith
    nlinarith
  have hC4 : 1.7 ≤ C := by
    by_contra h
    have h1 := pow_le_pow_left₀ hC0.le (not_le.1 h).le 6
    nlinarith
  by_contra hcon
  rw [not_le] at hcon
  have hd : 0 < 4.2 * C - w := by linarith
  have h1 : (1 + w ^ 2) * (4.2 * C - w) ^ 2 < 5 * (C ^ 6 - (1 + w ^ 2)) := by
    have h2 : (4.2 * C - w) ^ 2 < T ^ 2 := pow_lt_pow_left₀ (by linarith) hd.le two_ne_zero
    have h3 : 0 < 1 + w ^ 2 := by positivity
    have h4 := mul_lt_mul_of_pos_left (h2.trans_le hT) h3
    linarith
  -- a chord of the convex function `C⁶`
  have h6 : C ^ 6 ≤ 64 - 132 * (2 - C) := by
    have h2 := pow_le_pow_left₀ (by norm_num) hC4 2
    have h3 := pow_le_pow_left₀ (by norm_num) hC4 3
    have h4 := pow_le_pow_left₀ (by norm_num) hC4 4
    have h5 := pow_le_pow_left₀ (by norm_num) hC4 5
    have h6 : 0 ≤ (2 - C) * (C ^ 5 + 2 * C ^ 4 + 4 * C ^ 3 + 8 * C ^ 2 + 16 * C + 32 - 132) :=
      mul_nonneg (sub_nonneg.2 hC2) (by norm_num at h2 h3 h4 h5; linarith)
    linarith
  have h7 := quartic_pos hw (by linarith)
  have h8 := quartic_pos' hw (by linarith)
  have h9 : 0 ≤ (1 + w ^ 2) * (4.2 * (2 - C)) ^ 2 := by positivity
  nlinarith [mul_nonneg (sub_nonneg.2 hC2) h8, mul_nonneg (sub_nonneg.2 hC4) h7]

variable {ι : Type*} [Fintype ι]

/-- **The sum of at most six numbers** with `∏ (1 + w j²) ≤ C⁶` and `1 ≤ C ≤ 2` is at most
`4.2 C`. -/
theorem sum_le_of_prod_one_add_sq_le (hι : Fintype.card ι ≤ 6) {w : ι → ℝ} {C : ℝ} (hC1 : 1 ≤ C)
    (hC2 : C ≤ 2) (h : ∏ j, (1 + w j ^ 2) ≤ C ^ 6) : ∑ j, w j ≤ 4.2 * C := by
  classical
  have hι' : (Fintype.card ι : ℝ) ≤ 6 := by exact_mod_cast hι
  by_cases hk : ∃ k, 4.9 ≤ w k
  · obtain ⟨k, hk⟩ := hk
    rw [← add_sum_erase univ w (mem_univ k)]
    have h1 := one_add_sum_le (univ.erase k) (x := fun j => w j ^ 2) fun j => sq_nonneg _
    have h0 : 0 ≤ ∑ j ∈ univ.erase k, w j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
    refine large_case hC1 hC2 hk (P := ∏ j ∈ univ.erase k, (1 + w j ^ 2)) (by linarith) ?_ ?_
    · rwa [mul_prod_erase univ (fun j => 1 + w j ^ 2) (mem_univ k)]
    · refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul ?_ (by linarith) h0 (by norm_num))
      have h2 := card_erase_add_one (mem_univ k)
      rw [card_univ] at h2
      have h3 : #(univ.erase k) ≤ 5 := by omega
      exact_mod_cast h3
  · push Not at hk
    have h1 := sum_le_sum fun j (_ : j ∈ univ) => le_log_one_add_sq (hk j).le
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum,
      ← log_prod fun j _ => (by positivity : 1 + w j ^ 2 ≠ 0)] at h1
    have h2 := log_le_log (prod_pos fun j _ => by positivity) h
    rw [log_pow] at h2
    have h3 : log C ≤ C / 2 - 1 + log 2 := by
      have h4 := log_le_sub_one_of_pos (show 0 < C / 2 by linarith)
      rw [log_div (by linarith) two_ne_zero] at h4
      linarith
    have h4 := log_two_lt_d9
    push_cast at h2
    linarith

/-- **The reciprocals of at most six numbers** `ν j > 0` with `∏ (λ + ν j) = ∏ ν j`: if
`0 ≤ -Re λ ≤ Im λ`, then `Im λ ∑ 1/ν j ≤ 7.2`. -/
theorem im_mul_sum_inv_le_of_card_le_six (hι : Fintype.card ι ≤ 6) {lam : ℂ} {ν : ι → ℝ}
    (hν : ∀ j, 0 < ν j) (hre : lam.re ≤ 0) (him : 0 < lam.im) (h : -lam.re ≤ lam.im)
    (hF : ∏ j, (lam + ν j) = ∏ j, (ν j : ℂ)) : lam.im * ∑ j, (ν j)⁻¹ ≤ 7.2 := by
  set ρ := -lam.re / lam.im with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg (neg_nonneg.2 hre) him.le
  have hρ1 : ρ ≤ 1 := (div_le_one him).2 h
  have hre' : lam.re = -(ρ * lam.im) := by
    rw [hρ, div_mul_cancel₀ _ him.ne', neg_neg]
  set C := 1 + ρ ^ 2 with hC
  have hC1 : 1 ≤ C := le_add_of_nonneg_right (sq_nonneg ρ)
  have hC0 : 0 < C := by linarith
  have hC2 : C ≤ 2 := by nlinarith
  -- the numbers `w j = C Im λ / ν j - ρ`
  have h1 : ∏ j, (1 + (C * (lam.im * (ν j)⁻¹) - ρ) ^ 2) = C ^ Fintype.card ι := by
    have h2 : ∀ j, 1 + (C * (lam.im * (ν j)⁻¹) - ρ) ^ 2
        = C * (Complex.normSq (lam + ν j) / Complex.normSq (ν j)) := fun j => by
      have h3 := (hν j).ne'
      rw [Complex.normSq_ofReal, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, hre', hC]
      field_simp
      ring
    rw [prod_congr rfl fun j _ => h2 j, prod_mul_distrib, prod_const, card_univ, prod_div_distrib,
      ← map_prod, ← map_prod, hF, div_self, mul_one]
    exact Complex.normSq_eq_zero.not.2
      (prod_ne_zero_iff.2 fun j _ => Complex.ofReal_ne_zero.2 (hν j).ne')
  have h2 := sum_le_of_prod_one_add_sq_le hι hC1 hC2
    (h1.le.trans (pow_le_pow_right₀ hC1 hι))
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ← mul_sum] at h2
  have h3 : (Fintype.card ι : ℝ) * ρ ≤ 3 * C := by
    have h4 : (Fintype.card ι : ℝ) ≤ 6 := by exact_mod_cast hι
    nlinarith [sq_nonneg (ρ - 1)]
  refine le_of_mul_le_mul_left ?_ hC0
  linarith

end PhysicsMath.Mathematics
