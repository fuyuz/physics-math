module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# `∫₀¹ ln y/(1 - y) dy` and `∫₀¹ ln y/(1 + y) dy`

Term by term from the geometric series: `-π²/6` and `-π²/12`.

## Main results
- `integral_pow_mul_log`: `∫₀¹ yⁿ ln y dy = -1/(n + 1)²`
- `integrableOn_log_div_one_sub`, `integral_log_div_one_sub`, `integral_log_div_one_add`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Real MeasureTheory Set

/-- `∫₀¹ yⁿ ln y dy = -1/(n + 1)²`. -/
theorem integral_pow_mul_log (n : ℕ) :
    ∫ y in (0 : ℝ)..1, y ^ n * log y = -(1 / ((n : ℝ) + 1) ^ 2) := by
  have hn : (n : ℝ) + 1 ≠ 0 := (Nat.cast_add_one_pos n).ne'
  set F : ℝ → ℝ := fun y => y ^ n * (y * log y) / (n + 1) - y ^ (n + 1) / (n + 1) ^ 2 with hF
  have hc : Continuous F := by
    have := continuous_mul_log
    fun_prop
  have hd : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt F (y ^ n * log y) y := by
    intro y hy
    have h := (((hasDerivAt_pow (n + 1) y).mul (hasDerivAt_log hy.1.ne')).div_const
      ((n : ℝ) + 1)).sub ((hasDerivAt_pow (n + 1) y).div_const (((n : ℝ) + 1) ^ 2))
    have e : F = fun y => y ^ (n + 1) * log y / (n + 1) - y ^ (n + 1) / (n + 1) ^ 2 := by
      funext z
      rw [hF, pow_succ]
      ring
    rw [e]
    refine h.congr_deriv ?_
    have := hy.1.ne'
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp
    ring
  have hi : IntervalIntegrable (fun y => y ^ n * log y) volume 0 1 :=
    intervalIntegral.intervalIntegrable_log'.continuousOn_mul (by fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc.continuousOn hd hi, hF]
  simp [log_one]

private theorem summable_inv_sq : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
  have h := (summable_nat_add_iff 1).2 hasSum_zeta_two.summable
  simpa only [Nat.cast_add, Nat.cast_one] using h

/-- The integral of `ln y/(1 - ry)` term by term, for `r = ±1`. -/
private theorem hasSum_integral_log_div {r : ℝ} (hr : |r| = 1) :
    HasSum (fun n : ℕ => r ^ n * -(1 / ((n : ℝ) + 1) ^ 2))
      (∫ y in Ioo (0 : ℝ) 1, log y / (1 - r * y)) := by
  set f : ℕ → ℝ → ℝ := fun n y => r ^ n * (y ^ n * log y) with hf
  have hi : ∀ n, IntegrableOn (f n) (Ioo 0 1) := fun n => by
    have h : IntervalIntegrable (fun y => y ^ n * log y) volume 0 1 :=
      intervalIntegral.intervalIntegrable_log'.continuousOn_mul (by fun_prop)
    exact (((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 h).const_mul _)
  have hIoo : ∀ n : ℕ, ∫ y in Ioo (0 : ℝ) 1, y ^ n * log y = -(1 / ((n : ℝ) + 1) ^ 2) := by
    intro n
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow_mul_log]
  have hnorm : ∀ n, ∫ y in Ioo (0 : ℝ) 1, ‖f n y‖ = 1 / ((n : ℝ) + 1) ^ 2 := by
    intro n
    have e : ∀ y ∈ Ioo (0 : ℝ) 1, ‖f n y‖ = -(y ^ n * log y) := by
      intro y hy
      have h1 : y ^ n * log y ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hy.1.le n) (log_nonpos hy.1.le hy.2.le)
      rw [hf, norm_mul, norm_pow, Real.norm_eq_abs r, hr, one_pow, one_mul,
        Real.norm_of_nonpos h1]
    rw [setIntegral_congr_fun measurableSet_Ioo e, integral_neg, hIoo, neg_neg]
  have h := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioo (0 : ℝ) 1)) hi
    (by simpa only [hnorm] using summable_inv_sq)
  have e1 : (fun n => ∫ y in Ioo (0 : ℝ) 1, f n y)
      = fun n : ℕ => r ^ n * -(1 / ((n : ℝ) + 1) ^ 2) := by
    funext n
    rw [hf, integral_const_mul, hIoo]
  have e2 : ∫ y in Ioo (0 : ℝ) 1, ∑' n, f n y = ∫ y in Ioo (0 : ℝ) 1, log y / (1 - r * y) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
    have h1 : ‖r * y‖ < 1 := by
      rw [norm_mul, Real.norm_eq_abs r, hr, one_mul, Real.norm_of_nonneg hy.1.le]
      exact hy.2
    have h2 := (hasSum_geometric_of_norm_lt_one h1).mul_right (log y)
    rw [inv_mul_eq_div] at h2
    refine (HasSum.tsum_eq (h2.congr_fun fun n => ?_))
    rw [hf, mul_pow, mul_assoc]
  rwa [e1, e2] at h

theorem integrableOn_log_div_one_sub :
    IntegrableOn (fun y : ℝ => log y / (1 - y)) (Ioo 0 1) := by
  have hlog : IntegrableOn log (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      intervalIntegral.intervalIntegrable_log'
  have h2 : IntegrableOn (fun _ : ℝ => (2 : ℝ)) (Ioo 0 1) :=
    integrableOn_const measure_Ioo_lt_top.ne
  refine ((hlog.norm.const_mul 2).add h2).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  have h1 : 0 < 1 - y := sub_pos.2 hy.2
  have hl : log y ≤ 0 := log_nonpos hy.1.le hy.2.le
  rw [Pi.add_apply, norm_div, Real.norm_of_nonneg h1.le, Real.norm_of_nonpos hl,
    div_le_iff₀ h1]
  rcases le_total y (1 / 2) with h | h
  · nlinarith [mul_nonneg (neg_nonneg.2 hl) (by linarith : (0 : ℝ) ≤ 1 - 2 * y)]
  · have h3 := self_le_sinh_iff.2 (neg_nonneg.2 hl)
    rw [sinh_eq, neg_neg, exp_neg, exp_log hy.1] at h3
    have h4 : (y⁻¹ - y) / 2 ≤ 2 * (1 - y) := by
      have h5 : y⁻¹ - y = (1 - y) * (1 + y) / y := by
        have := hy.1.ne'
        field_simp
        ring
      rw [h5, div_div, div_le_iff₀ (mul_pos hy.1 two_pos)]
      nlinarith [mul_nonneg h1.le (by linarith : (0 : ℝ) ≤ 3 * y - 1)]
    nlinarith [mul_nonneg (neg_nonneg.2 hl) h1.le]

/-- `∫₀¹ ln y/(1 - y) dy = -π²/6`. -/
theorem integral_log_div_one_sub :
    ∫ y in Ioo (0 : ℝ) 1, log y / (1 - y) = -(π ^ 2 / 6) := by
  have h := hasSum_integral_log_div (r := 1) abs_one
  simp only [one_pow, one_mul] at h
  have h2 := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, div_zero, sub_zero, Nat.cast_add, Nat.cast_one] at h2
  exact h.unique h2.neg

/-- `∫₀¹ ln y/(1 + y) dy = -π²/12`. -/
theorem integral_log_div_one_add :
    ∫ y in Ioo (0 : ℝ) 1, log y / (1 + y) = -(π ^ 2 / 12) := by
  have h := hasSum_integral_log_div (r := -1) (by rw [abs_neg, abs_one])
  simp only [neg_one_mul, sub_neg_eq_add] at h
  -- the terms with even and with odd index
  set g : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) ^ 2 with hg
  have hall : HasSum g (π ^ 2 / 6) := by
    have h2 := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
    simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, div_zero, sub_zero, Nat.cast_add, Nat.cast_one] at h2
    exact h2
  have hodd : HasSum (fun k => g (2 * k + 1)) (π ^ 2 / 24) := by
    have h2 := hall.mul_left (1 / 4)
    rw [show 1 / 4 * (π ^ 2 / 6) = π ^ 2 / 24 by ring] at h2
    refine h2.congr_fun fun k => ?_
    simp only [hg]
    push_cast
    field_simp
    ring
  have heven : HasSum (fun k => g (2 * k)) (π ^ 2 / 8) := by
    have hs : Summable fun k => g (2 * k) :=
      hall.summable.comp_injective (mul_right_injective₀ two_ne_zero)
    have h2 := (hs.hasSum.even_add_odd hodd).unique hall
    have e : ∑' k, g (2 * k) = π ^ 2 / 8 := by linear_combination h2
    exact e ▸ hs.hasSum
  have h3 : HasSum (fun n : ℕ => (-1 : ℝ) ^ n * -g n) (-(π ^ 2 / 8) + π ^ 2 / 24) := by
    refine HasSum.even_add_odd (heven.neg.congr_fun fun k => ?_) (hodd.congr_fun fun k => ?_)
    · rw [pow_mul, neg_one_sq, one_pow, one_mul]
    · rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul, neg_neg]
  rw [h.unique h3]
  ring

end PhysicsMath.Mathematics
