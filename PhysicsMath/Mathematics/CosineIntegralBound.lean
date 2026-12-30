module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import PhysicsMath.Mathematics.CosineMoments

/-!
# Bounds of `∫_0^{2π} (1 - cos u)/u du`

Integrating the Taylor bounds of `cos` gives
`2.42 < ∫_0^{2π} (1 - cos u)/u du < 2.46` (the value is `2.4376…`). Pure mathematics.

## Main results
- `integral_one_sub_cos_div_bounds`
-/

@[expose] public section

open Real Finset intervalIntegral

namespace PhysicsMath.Mathematics

/-- The Taylor polynomial of `(1 - cos u)/u` with `m` terms. -/
private noncomputable def cinPartial (m : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ range m, (-1) ^ k * u ^ (2 * k + 1) / (2 * k + 2).factorial

private theorem sum_cos_eq (m : ℕ) (u : ℝ) :
    ∑ k ∈ range (m + 1), (-1) ^ k * u ^ (2 * k) / ((2 * k).factorial : ℝ)
      = 1 - u * cinPartial m u := by
  rw [sum_range_succ', cinPartial, mul_sum]
  have h : ∑ k ∈ range m, (-1) ^ (k + 1) * u ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ)
      = -∑ k ∈ range m, u * ((-1) ^ k * u ^ (2 * k + 1) / (2 * k + 2).factorial) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_add, mul_one]
    ring
  rw [h]
  simp only [pow_zero, mul_zero, Nat.factorial_zero, Nat.cast_one, one_mul, div_one]
  ring

private theorem integral_cinPartial (m : ℕ) (b : ℝ) :
    ∫ u in (0 : ℝ)..b, cinPartial m u
      = ∑ k ∈ range m, (-1) ^ k * b ^ (2 * k + 2) / ((2 * k + 2) * (2 * k + 2).factorial) := by
  unfold cinPartial
  rw [integral_finsetSum fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _]
  refine sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_pow,
    zero_pow (Nat.succ_ne_zero _), sub_zero]
  push_cast
  field_simp
  ring

/-- `(1 - cos u)/u`, which vanishes at `0`, is continuous. -/
theorem continuous_one_sub_cos_div : Continuous fun u : ℝ => (1 - cos u) / u := by
  have e : (fun u : ℝ => (1 - cos u) / u) = fun u => u / 2 * sinc (u / 2) ^ 2 := by
    funext u
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    have h : 1 - cos u = 2 * sin (u / 2) ^ 2 := by
      have := cos_two_mul' (u / 2)
      rw [mul_div_cancel₀ u two_ne_zero] at this
      linear_combination -this - sin_sq_add_cos_sq (u / 2)
    rw [sinc_of_ne_zero (div_ne_zero hu two_ne_zero), h]
    field_simp
  rw [e]
  have := continuous_sinc
  fun_prop

/-- `2.42 < ∫_0^{2π} (1 - cos u)/u du < 2.46`. -/
theorem integral_one_sub_cos_div_bounds :
    2.42 < ∫ u in (0 : ℝ)..2 * π, (1 - cos u) / u ∧
      ∫ u in (0 : ℝ)..2 * π, (1 - cos u) / u < 2.46 := by
  have hg := (continuous_one_sub_cos_div).intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * π)
  have hp : ∀ m, IntervalIntegrable (cinPartial m) MeasureTheory.volume 0 (2 * π) := fun m =>
    Continuous.intervalIntegrable (by unfold cinPartial; fun_prop) _ _
  have h2π : (0 : ℝ) ≤ 2 * π := Real.two_pi_pos.le
  have lower : ∫ u in (0 : ℝ)..2 * π, cinPartial 8 u
      ≤ ∫ u in (0 : ℝ)..2 * π, (1 - cos u) / u := by
    refine integral_mono_on_of_le_Ioo h2π (hp 8) hg fun u hu => ?_
    rw [le_div_iff₀ hu.1]
    have h := cos_le_sum u (n := 8 + 1) (by decide)
    rw [sum_cos_eq] at h
    linarith
  have upper : ∫ u in (0 : ℝ)..2 * π, (1 - cos u) / u
      ≤ ∫ u in (0 : ℝ)..2 * π, cinPartial 9 u := by
    refine integral_mono_on_of_le_Ioo h2π hg (hp 9) fun u hu => ?_
    rw [div_le_iff₀ hu.1]
    have h := sum_le_cos u (n := 9 + 1) (by decide) (by decide)
    rw [sum_cos_eq] at h
    linarith
  have l1 : (3.141592 : ℝ) < π := pi_gt_d6
  have l2 : π < 3.141593 := pi_lt_d6
  have b : ∀ n : ℕ, n ≠ 0 → (2 * 3.141592 : ℝ) ^ n < (2 * π) ^ n ∧
      (2 * π) ^ n < (2 * 3.141593 : ℝ) ^ n := fun n hn =>
    ⟨pow_lt_pow_left₀ (by linarith) (by norm_num) hn,
      pow_lt_pow_left₀ (by linarith) h2π hn⟩
  have b2 := b 2 (by norm_num)
  have b4 := b 4 (by norm_num)
  have b6 := b 6 (by norm_num)
  have b8 := b 8 (by norm_num)
  have b10 := b 10 (by norm_num)
  have b12 := b 12 (by norm_num)
  have b14 := b 14 (by norm_num)
  have b16 := b 16 (by norm_num)
  have b18 := b 18 (by norm_num)
  rw [integral_cinPartial] at lower upper
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at lower upper
  norm_num at lower upper b2 b4 b6 b8 b10 b12 b14 b16 b18
  constructor
  · linarith [b2.1, b4.2, b6.1, b8.2, b10.1, b12.2, b14.1, b16.2]
  · linarith [b2.2, b4.1, b6.2, b8.1, b10.2, b12.1, b14.2, b16.1, b18.2]

end PhysicsMath.Mathematics
