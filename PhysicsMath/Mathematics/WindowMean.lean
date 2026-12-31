module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Integrals over a window of fixed length that moves to infinity

If `s^q P(s)` differs from a bounded function `g` by something that tends to zero, and the
integrals of `g` over every window of the length `T` vanish, then `t^q ∫_t^{t+T} P → 0`. Pure
analysis; no physical assumption is used.

## Main results
- `tendsto_rpow_mul_integral_window`
-/

@[expose] public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace PhysicsMath.Mathematics

/-- **The mean over a moving window** of a function that approaches, after multiplication with
`s^q`, a function of zero mean. -/
theorem tendsto_rpow_mul_integral_window {P g : ℝ → ℝ} {q T G : ℝ} (hq : 0 ≤ q) (hT : 0 < T)
    (hPc : ContinuousOn P (Ioi 0)) (hgc : Continuous g) (hg0 : ∀ t, ∫ s in t..t + T, g s = 0)
    (hgb : ∀ s, |g s| ≤ G) (herr : Tendsto (fun s => s ^ q * P s - g s) atTop (𝓝 0)) :
    Tendsto (fun t => t ^ q * ∫ s in t..t + T, P s) atTop (𝓝 0) := by
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hgb 0)
  have hratio : Tendsto (fun t => (t / (t + T)) ^ q) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t => t / (t + T)) atTop (𝓝 1) := by
      have h2 : Tendsto (fun t : ℝ => 1 - T / (t + T)) atTop (𝓝 (1 - 0)) :=
        (tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right _ _ tendsto_id)).const_sub 1
      rw [sub_zero] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      have : t + T ≠ 0 := by positivity
      rw [eq_div_iff this, sub_mul, one_mul, div_mul_cancel₀ _ this, add_sub_cancel_right]
    have h3 := h1.rpow_const (p := q) (Or.inr (by linarith))
    rwa [one_rpow] at h3
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ := ε / (2 * T * (G + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨N1, h1⟩ := Metric.tendsto_atTop.1 herr δ hδ0
  obtain ⟨N2, h2⟩ := Metric.tendsto_atTop.1 hratio δ hδ0
  refine ⟨max (max N1 N2) 1, fun t ht => ?_⟩
  have ht1 : N1 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have ht2 : N2 ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
  have ht0 : 0 < t := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) ht)
  have hint : IntervalIntegrable (fun s => t ^ q * P s) volume t
      (t + T) := by
    refine (ContinuousOn.intervalIntegrable ?_).const_mul _
    rw [uIcc_of_le (by linarith)]
    exact hPc.mono fun s hs => lt_of_lt_of_le ht0 hs.1
  have hb : ∀ s ∈ uIoc t (t + T),
      ‖t ^ q * P s - g s‖ ≤ δ * (G + 1) := by
    intro s hs
    rw [uIoc_of_le (by linarith)] at hs
    have hs0 : 0 < s := ht0.trans hs.1
    set r := (t / s) ^ q with hr
    have hr1 : r ≤ 1 := rpow_le_one (div_nonneg ht0.le hs0.le)
      ((div_le_one hs0).2 hs.1.le) hq
    have hr0 : 0 ≤ r := rpow_nonneg (div_nonneg ht0.le hs0.le) _
    have hrl : 1 - δ ≤ r := by
      have h3 := h2 t ht2
      rw [Real.dist_eq] at h3
      have h4 : (t / (t + T)) ^ q ≤ r :=
        rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left ht0.le hs0 hs.2) hq
      linarith [(abs_lt.1 h3).1]
    have he : t ^ q * P s - g s = r * (s ^ q * P s - g s) - (1 - r) * g s := by
      have h5 : r * (s ^ q * P s) = t ^ q * P s := by
        rw [hr, div_rpow ht0.le hs0.le, ← mul_assoc,
          div_mul_cancel₀ _ (rpow_pos_of_pos hs0 _).ne']
      rw [← h5]
      ring
    have h6 : |s ^ q * P s - g s| ≤ δ := by
      have := h1 s (ht1.trans hs.1.le)
      rw [Real.dist_eq, sub_zero] at this
      exact this.le
    rw [he, Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hr0, abs_of_nonneg (sub_nonneg.2 hr1), mul_add,
      mul_one, add_comm (δ * G)]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hr1).trans h6)
      (mul_le_mul (by linarith) (hgb s) (abs_nonneg _) hδ0.le)
  have h7 := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [intervalIntegral.integral_sub hint (hgc.intervalIntegrable _ _), hg0, sub_zero,
    intervalIntegral.integral_const_mul, add_sub_cancel_left, abs_of_pos hT] at h7
  rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
  refine lt_of_le_of_lt h7 ?_
  have h8 : δ * (G + 1) * T = ε / 2 := by
    have : G + 1 ≠ 0 := by positivity
    have := hT.ne'
    rw [hδ]
    field_simp
  rw [h8]
  exact half_lt_self hε

end PhysicsMath.Mathematics
