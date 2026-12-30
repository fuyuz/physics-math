module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Riemann sums with two tags, and the mean square of a function

For a continuous function `g` of two variables the sums `∑ g(ζ_i, η_i)/n`, with two points
`ζ_i, η_i` chosen anywhere in the `i`-th of `n` equal parts of `[0, 1]`, tend to `∫₀¹ g(t, t)`.
Also the inequality `(∫ f)² ≤ (b - a) ∫ f²` with its case of equality. Pure analysis; no physical
assumption is used.

## Main results
- `tendsto_taggedRiemannSum`
- `sq_integral_le_mul_integral_sq`, `sq_integral_eq_mul_integral_sq_iff`
-/

@[expose] public section

open Set Filter MeasureTheory
open Finset (range mem_range card_range sum_div sum_sub_distrib sum_const sum_le_sum
  abs_sum_le_sum_abs)
open scoped Topology

namespace PhysicsMath.Mathematics

/-- **Riemann sums with two independent tags** tend to the integral along the diagonal. -/
theorem tendsto_taggedRiemannSum {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    {ζ η : ℕ → ℕ → ℝ}
    (hζ : ∀ n i : ℕ, i < n → ζ n i ∈ Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n))
    (hη : ∀ n i : ℕ, i < n → η n i ∈ Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n)) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, g (ζ n i, η n i)) / n) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, g (t, t))) := by
  have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hg
  rw [Metric.uniformContinuousOn_iff_le] at huc
  have hdiag : ContinuousOn (fun t => g (t, t)) (Icc 0 1) :=
    hg.comp (continuousOn_id.prodMk continuousOn_id) fun t ht => ⟨ht, ht⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := huc (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N + 1, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr ((Nat.succ_pos N).trans_le hn)
  have hsmall : 1 / (n : ℝ) ≤ δ := by
    refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hN.le
    exact_mod_cast hn
  have hsub : ∀ i < n, Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n) ⊆ Icc 0 1 := by
    intro i hi
    refine Icc_subset_Icc (by positivity) ((div_le_one hn0).mpr ?_)
    exact_mod_cast hi
  have hle : ∀ i : ℕ, (i : ℝ) / n ≤ ((i : ℝ) + 1) / n := fun i =>
    div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hn0.le
  have hint : ∀ i < n, IntervalIntegrable (fun t => g (t, t)) volume ((i : ℝ) / n)
      (((i : ℝ) + 1) / n) := fun i hi =>
    (hdiag.mono (hsub i hi)).intervalIntegrable_of_Icc (hle i)
  have hsum : ∑ i ∈ range n, ∫ t in ((i : ℝ) / n)..(((i : ℝ) + 1) / n), g (t, t)
      = ∫ t in (0 : ℝ)..1, g (t, t) := by
    have h1 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (f := fun t => g (t, t)) (a := fun i : ℕ => (i : ℝ) / n) (n := n) fun i hi => by
        simpa only [Nat.cast_add, Nat.cast_one] using hint i hi
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_div] at h1
    rwa [div_self hn0.ne'] at h1
  have hcell : ∀ i ∈ range n, |g (ζ n i, η n i) / n
      - ∫ t in ((i : ℝ) / n)..(((i : ℝ) + 1) / n), g (t, t)| ≤ ε / 2 / n := by
    intro i hi
    have hi' := mem_range.mp hi
    have hlen : ((i : ℝ) + 1) / n - (i : ℝ) / n = 1 / n := by ring
    have h1 : ∫ _ in ((i : ℝ) / n)..(((i : ℝ) + 1) / n), g (ζ n i, η n i)
        = g (ζ n i, η n i) / n := by
      rw [intervalIntegral.integral_const, hlen, smul_eq_mul, one_div_mul_eq_div]
    rw [← h1, ← intervalIntegral.integral_sub intervalIntegrable_const (hint i hi'),
      ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2) fun t ht => ?_).trans_eq
      (by rw [hlen, abs_of_pos (one_div_pos.mpr hn0), mul_one_div])
    rw [uIoc_of_le (hle i)] at ht
    have htc : t ∈ Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n) := Ioc_subset_Icc_self ht
    have hdist : ∀ x ∈ Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n), dist x t ≤ δ := fun x hx =>
      (Real.dist_le_of_mem_Icc hx htc).trans (hlen ▸ hsmall)
    rw [← dist_eq_norm]
    refine h _ ⟨hsub i hi' (hζ n i hi'), hsub i hi' (hη n i hi')⟩ _
      ⟨hsub i hi' htc, hsub i hi' htc⟩ ?_
    exact max_le (hdist _ (hζ n i hi')) (hdist _ (hη n i hi'))
  rw [Real.dist_eq, sum_div, ← hsum, ← sum_sub_distrib]
  refine lt_of_le_of_lt ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hcell)) ?_
  rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ hn0.ne']
  exact half_lt_self hε

/-- `∫ (f - m)² = ∫ f² - (∫ f)²/(b - a)` for the mean `m` of `f`. -/
theorem integral_sub_mean_sq {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    ∫ t in a..b, (f t - (∫ s in a..b, f s) / (b - a)) ^ 2
      = (∫ t in a..b, f t ^ 2) - (∫ s in a..b, f s) ^ 2 / (b - a) := by
  set I := ∫ s in a..b, f s with hI
  set m := I / (b - a) with hm
  have h1 : IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab.le
  have h2 : IntervalIntegrable (fun t => f t ^ 2) volume a b :=
    (hf.pow 2).intervalIntegrable_of_Icc hab.le
  have h3 : (fun t => (f t - m) ^ 2) = fun t => f t ^ 2 - 2 * m * f t + m ^ 2 := by
    funext t
    ring
  rw [h3, intervalIntegral.integral_add (h2.sub (h1.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub h2 (h1.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, ← hI, hm]
  have := (sub_pos.mpr hab).ne'
  field_simp
  ring

/-- `(∫ f)² ≤ (b - a) ∫ f²`. -/
theorem sq_integral_le_mul_integral_sq {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    (∫ t in a..b, f t) ^ 2 ≤ (b - a) * ∫ t in a..b, f t ^ 2 := by
  rcases hab.eq_or_lt with rfl | h
  · simp
  have h1 := integral_sub_mean_sq h hf
  have h2 : 0 ≤ ∫ t in a..b, (f t - (∫ s in a..b, f s) / (b - a)) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
  rw [h1, sub_nonneg, div_le_iff₀' (sub_pos.mpr h)] at h2
  exact h2

/-- **Equality holds exactly for a constant function.** -/
theorem sq_integral_eq_mul_integral_sq_iff {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) :
    (∫ t in a..b, f t) ^ 2 = (b - a) * ∫ t in a..b, f t ^ 2 ↔ ∃ c, ∀ t ∈ Icc a b, f t = c := by
  constructor
  · intro heq
    set m := (∫ s in a..b, f s) / (b - a) with hm
    refine ⟨m, fun t ht => ?_⟩
    have h0 : ∫ t in a..b, (f t - m) ^ 2 = 0 := by
      rw [hm, integral_sub_mean_sq hab hf, heq, mul_div_cancel_left₀ _ (sub_pos.mpr hab).ne',
        sub_self]
    by_contra hne
    have h1 : 0 < ∫ t in a..b, (f t - m) ^ 2 :=
      intervalIntegral.integral_pos hab ((hf.sub continuousOn_const).pow 2)
        (fun _ _ => sq_nonneg _) ⟨t, ht, sq_pos_of_ne_zero (sub_ne_zero.mpr hne)⟩
    exact h1.ne' h0
  · rintro ⟨c, hc⟩
    have h : ∀ g : ℝ → ℝ, ∫ t in a..b, g (f t) = (b - a) * g c := fun g => by
      rw [← smul_eq_mul, ← intervalIntegral.integral_const]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hab.le] at ht
      exact congrArg g (hc t ht)
    rw [h fun x => x ^ 2, h fun x => x]
    ring

end PhysicsMath.Mathematics
