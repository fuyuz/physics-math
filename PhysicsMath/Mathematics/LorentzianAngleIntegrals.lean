module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The integrals of `1/(1 - β² z²)` and of its square over `[-1, 1]`

## Main results
- `integral_inv_one_sub_sq_mul_sq`: `∫₋₁¹ dz/(1 - β²z²) = ln((1 + β)/(1 - β))/β`
- `integral_inv_sq_one_sub_sq_mul_sq`: `∫₋₁¹ dz/(1 - β²z²)² = 1/(1 - β²) + ln(…)/(2β)`
- `tendsto_log_div_self`: `ln((1 + β)/(1 - β))/β → 2` as `β → 0`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Real Set Filter
open scoped Topology

/-- The derivative of `ln((1 + x)/(1 - x))` is `2/(1 - x²)`. -/
theorem hasDerivAt_log_one_add_div_one_sub {x : ℝ} (h1 : -1 < x) (h2 : x < 1) :
    HasDerivAt (fun y => log ((1 + y) / (1 - y))) (2 / (1 - x ^ 2)) x := by
  have hp : (0 : ℝ) < 1 + x := by linarith
  have hm : (0 : ℝ) < 1 - x := sub_pos.2 h2
  have h3 := (((hasDerivAt_id x).const_add 1).div ((hasDerivAt_id x).const_sub 1) hm.ne').log
    (div_pos hp hm).ne'
  refine h3.congr_deriv ?_
  have h4 : (1 : ℝ) - x ^ 2 = (1 + x) * (1 - x) := by ring
  simp only [id_eq, Pi.div_apply]
  rw [h4]
  field_simp
  ring

private theorem abs_mul_lt {β z : ℝ} (h0 : 0 < β) (h1 : β < 1) (hz : z ∈ Icc (-1 : ℝ) 1) :
    -1 < β * z ∧ β * z < 1 ∧ 0 < 1 - β ^ 2 * z ^ 2 := by
  have h : |β * z| < 1 := by
    rw [abs_mul, abs_of_pos h0]
    exact (mul_le_of_le_one_right h0.le (abs_le.2 hz)).trans_lt h1
  have h2 := abs_lt.1 h
  refine ⟨h2.1, h2.2, ?_⟩
  rw [← mul_pow, sub_pos, sq_lt_one_iff_abs_lt_one]
  exact h

private theorem continuousOn_inv_pow {β : ℝ} (h0 : 0 < β) (h1 : β < 1) (k : ℕ) :
    ContinuousOn (fun z : ℝ => ((1 - β ^ 2 * z ^ 2) ^ k)⁻¹) (uIcc (-1) 1) := by
  rw [uIcc_of_le (by norm_num)]
  exact (Continuous.continuousOn (by fun_prop)).inv₀ fun z hz =>
    pow_ne_zero k (abs_mul_lt h0 h1 hz).2.2.ne'

private theorem hasDerivAt_log_mul {β z : ℝ} (h0 : 0 < β) (h1 : β < 1)
    (hz : z ∈ Icc (-1 : ℝ) 1) :
    HasDerivAt (fun y => log ((1 + β * y) / (1 - β * y)) / (2 * β)) (1 - β ^ 2 * z ^ 2)⁻¹ z := by
  obtain ⟨a, b, c⟩ := abs_mul_lt h0 h1 hz
  have h := (hasDerivAt_log_one_add_div_one_sub a b).comp z ((hasDerivAt_id z).const_mul β)
  refine (h.div_const (2 * β)).congr_deriv ?_
  rw [mul_pow]
  have := h0.ne'
  have := c.ne'
  field_simp

private theorem log_at_neg_one (β : ℝ) :
    log ((1 + β * -1) / (1 - β * -1)) = -log ((1 + β) / (1 - β)) := by
  rw [mul_neg_one, ← sub_eq_add_neg, sub_neg_eq_add, ← log_inv, inv_div]

/-- `∫₋₁¹ dz/(1 - β²z²) = ln((1 + β)/(1 - β))/β` for `0 < β < 1`. -/
theorem integral_inv_one_sub_sq_mul_sq {β : ℝ} (h0 : 0 < β) (h1 : β < 1) :
    ∫ z in (-1 : ℝ)..1, (1 - β ^ 2 * z ^ 2)⁻¹ = log ((1 + β) / (1 - β)) / β := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y => log ((1 + β * y) / (1 - β * y)) / (2 * β))
    (fun z hz => hasDerivAt_log_mul h0 h1 (by rwa [uIcc_of_le (by norm_num)] at hz))
    (by simpa using (continuousOn_inv_pow h0 h1 1).intervalIntegrable)]
  rw [log_at_neg_one, mul_one]
  have := h0.ne'
  field_simp
  ring

/-- `∫₋₁¹ dz/(1 - β²z²)² = 1/(1 - β²) + ln((1 + β)/(1 - β))/(2β)` for `0 < β < 1`. -/
theorem integral_inv_sq_one_sub_sq_mul_sq {β : ℝ} (h0 : 0 < β) (h1 : β < 1) :
    ∫ z in (-1 : ℝ)..1, ((1 - β ^ 2 * z ^ 2) ^ 2)⁻¹
      = (1 - β ^ 2)⁻¹ + log ((1 + β) / (1 - β)) / (2 * β) := by
  have hd : ∀ z ∈ Icc (-1 : ℝ) 1, HasDerivAt
      (fun y => y / (2 * (1 - β ^ 2 * y ^ 2))
        + log ((1 + β * y) / (1 - β * y)) / (2 * β) / 2)
      ((1 - β ^ 2 * z ^ 2) ^ 2)⁻¹ z := by
    intro z hz
    have c := (abs_mul_lt h0 h1 hz).2.2
    have hD : HasDerivAt (fun y => 2 * (1 - β ^ 2 * y ^ 2))
        (2 * -(β ^ 2 * (2 * z))) z := by
      simpa using (((hasDerivAt_pow 2 z).const_mul (β ^ 2)).const_sub 1).const_mul 2
    have h3 := ((hasDerivAt_id z).div hD (mul_ne_zero two_ne_zero c.ne')).add
      ((hasDerivAt_log_mul h0 h1 hz).div_const 2)
    refine h3.congr_deriv ?_
    have := c.ne'
    simp only [id_eq]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z hz => hd z (by rwa [uIcc_of_le (by norm_num)] at hz))
    (continuousOn_inv_pow h0 h1 2).intervalIntegrable]
  have h2 : 1 - β ^ 2 ≠ 0 := by
    have := pow_lt_one₀ h0.le h1 two_ne_zero
    linarith
  rw [log_at_neg_one, mul_one, neg_one_sq, one_pow, mul_one]
  have := h0.ne'
  field_simp
  ring

/-- `ln((1 + β)/(1 - β))/β → 2` as `β → 0`. -/
theorem tendsto_log_div_self :
    Tendsto (fun β : ℝ => log ((1 + β) / (1 - β)) / β) (𝓝[≠] 0) (𝓝 2) := by
  have h := (hasDerivAt_log_one_add_div_one_sub (x := 0) (by norm_num)
    one_pos).tendsto_slope_zero
  have e : (2 : ℝ) / (1 - 0 ^ 2) = 2 := by norm_num
  rw [e] at h
  refine h.congr fun t => ?_
  rw [zero_add, add_zero, sub_zero, div_one, log_one, sub_zero, smul_eq_mul, inv_mul_eq_div]

end PhysicsMath.Mathematics
