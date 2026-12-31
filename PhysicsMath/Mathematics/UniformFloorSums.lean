module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Sums up to `⌊x V⌋` as Riemann sums, uniformly in `x`

For a continuous `g` on `[0, b]` and points `θ V k` in `[k/V, (k+1)/V]`,
`V⁻¹ ∑_{k < ⌊xV⌋} g (θ V k) → ∫₀ˣ g` as `V → ∞`, uniformly for `x ∈ [0, b]`. The same holds for
`g = log` with the right ends of the intervals, where `g` is not bounded: the sum is
`log n! - n log V`. Pure analysis; no physical assumption is used.

## Main results
- `tendstoUniformlyOn_floorSum`
- `tendstoUniformlyOn_floorSum_log`
-/

@[expose] public section

open Set Filter Real MeasureTheory
open scoped Topology Nat

namespace PhysicsMath.Mathematics

variable {b : ℝ} {g : ℝ → ℝ}

private theorem floor_div_le {x V : ℝ} (hx : 0 ≤ x) (hV : 0 < V) : (⌊x * V⌋₊ : ℝ) / V ≤ x := by
  rw [div_le_iff₀ hV]
  exact Nat.floor_le (mul_nonneg hx hV.le)

private theorem sub_floor_div_le {x V : ℝ} (hV : 0 < V) : x - (⌊x * V⌋₊ : ℝ) / V ≤ 1 / V := by
  have h := (Nat.lt_floor_add_one (x * V)).le
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hV, add_comm]
  exact h

/-- The error of the Riemann sum over the whole intervals. -/
private theorem abs_sum_sub_integral_le (hg : ContinuousOn g (Icc 0 b)) {V ε : ℝ} (hV : 0 < V)
    {n : ℕ} (hn : (n : ℝ) / V ≤ b) {θ : ℕ → ℝ}
    (hθ : ∀ k : ℕ, θ k ∈ Icc ((k : ℝ) / V) (((k : ℝ) + 1) / V))
    (hε : ∀ s ∈ Icc (0 : ℝ) b, ∀ t ∈ Icc (0 : ℝ) b, |s - t| ≤ 1 / V → |g s - g t| ≤ ε) :
    |(∑ k ∈ Finset.range n, g (θ k)) / V - ∫ t in (0 : ℝ)..(n : ℝ) / V, g t|
      ≤ ε * ((n : ℝ) / V) := by
  have hsub : ∀ k < n, Icc ((k : ℝ) / V) (((k : ℝ) + 1) / V) ⊆ Icc 0 b := fun k hk => by
    refine Icc_subset_Icc (by positivity) (le_trans ?_ hn)
    gcongr
    exact_mod_cast hk
  have hle : ∀ k : ℕ, (k : ℝ) / V ≤ ((k : ℝ) + 1) / V := fun k => by
    gcongr
    linarith
  have hint : ∀ k < n, IntervalIntegrable g volume ((k : ℝ) / V) (((k + 1 : ℕ) : ℝ) / V) :=
    fun k hk => by
      rw [Nat.cast_add_one]
      exact (hg.mono (hsub k hk)).intervalIntegrable_of_Icc (hle k)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ) / V) hint
  rw [Nat.cast_zero, zero_div] at hsum
  have hk : ∀ k < n, |g (θ k) / V - ∫ t in (k : ℝ) / V..((k + 1 : ℕ) : ℝ) / V, g t| ≤ ε / V := by
    intro k hk
    have hw : ((k : ℝ) + 1) / V - (k : ℝ) / V = 1 / V := by ring
    have hc : g (θ k) / V = ∫ _ in (k : ℝ) / V..((k : ℝ) + 1) / V, g (θ k) := by
      rw [intervalIntegral.integral_const, hw, smul_eq_mul, one_div_mul_eq_div]
    have hi : IntervalIntegrable g volume ((k : ℝ) / V) (((k : ℝ) + 1) / V) :=
      (hg.mono (hsub k hk)).intervalIntegrable_of_Icc (hle k)
    rw [Nat.cast_add_one, hc, ← intervalIntegral.integral_sub intervalIntegrable_const hi,
      ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) fun t ht => ?_).trans ?_
    · rw [uIoc_of_le (hle k)] at ht
      have htI : t ∈ Icc ((k : ℝ) / V) (((k : ℝ) + 1) / V) := Ioc_subset_Icc_self ht
      rw [Real.norm_eq_abs]
      refine hε _ (hsub k hk (hθ k)) _ (hsub k hk htI) ?_
      rw [← hw]
      exact abs_sub_le_of_le_of_le (hθ k).1 (hθ k).2 htI.1 htI.2
    · rw [hw, abs_of_pos (by positivity), mul_one_div]
  rw [← hsum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun k hk' => hk k (Finset.mem_range.1 hk')).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- **Sums up to `⌊xV⌋` tend to integrals**, uniformly in `x`. -/
theorem tendstoUniformlyOn_floorSum (hg : ContinuousOn g (Icc 0 b)) {θ : ℝ → ℕ → ℝ}
    (hθ : ∀ V, 0 < V → ∀ k : ℕ, θ V k ∈ Icc ((k : ℝ) / V) (((k : ℝ) + 1) / V)) :
    TendstoUniformlyOn (fun V x => (∑ k ∈ Finset.range ⌊x * V⌋₊, g (θ V k)) / V)
      (fun x => ∫ t in (0 : ℝ)..x, g t) atTop (Icc 0 b) := by
  rcases lt_or_ge b 0 with hb | hb
  · rw [Icc_eq_empty hb.not_ge]
    exact tendstoUniformlyOn_empty
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (left_mem_Icc.2 hb))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set η := ε / (2 * (b + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) η hη0
  have h1 : ∀ᶠ V : ℝ in atTop, 1 / V < δ ∧ C * (1 / V) < ε / 2 := by
    have h0 : Tendsto (fun V : ℝ => 1 / V) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun V : ℝ => C * (1 / V)) atTop (𝓝 0) := by simpa using h0.const_mul C
    exact (h0.eventually_lt_const hδ).and (h2.eventually_lt_const (half_pos hε))
  filter_upwards [h1, eventually_gt_atTop 0] with V hV hV0 x hx
  set n := ⌊x * V⌋₊ with hn
  have hnx : (n : ℝ) / V ≤ x := floor_div_le hx.1 hV0
  have hnb := hnx.trans hx.2
  have hmem : (n : ℝ) / V ∈ Icc (0 : ℝ) b := ⟨by positivity, hnb⟩
  have hsum := abs_sum_sub_integral_le hg hV0 hnb (hθ V hV0) (ε := η)
    (fun s hs t ht hst => by
      rw [← Real.dist_eq]
      exact (huc s hs t ht (by rw [Real.dist_eq]; exact hst.trans_lt hV.1)).le)
  have hsubI : ∀ c ∈ Icc (0 : ℝ) b, ∀ d ∈ Icc (0 : ℝ) b, IntervalIntegrable g volume c d :=
    fun c hc d hd => (hg.mono (uIcc_subset_Icc hc hd)).intervalIntegrable
  have htail : |∫ t in (n : ℝ) / V..x, g t| ≤ C * (1 / V) := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun t ht => hC t ?_).trans
      (mul_le_mul_of_nonneg_left ?_ hC0)
    · exact uIcc_subset_Icc hmem hx (uIoc_subset_uIcc ht)
    · rw [abs_of_nonneg (sub_nonneg.2 hnx)]
      exact sub_floor_div_le hV0
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hsubI 0 (left_mem_Icc.2 hb) _ hmem) (hsubI _ hmem x hx)
  have hmain : η * ((n : ℝ) / V) < ε / 2 := by
    refine (mul_le_mul_of_nonneg_left hnb hη0.le).trans_lt ?_
    rw [hη, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
    linear_combination 2 * hε
  rw [Real.dist_eq, abs_sub_comm, ← hsplit, ← sub_sub]
  refine (abs_sub _ _).trans_lt ?_
  linarith [hV.2]

/-- `n log n - n ≤ log n! ≤ (n + 1) log n - n + 1`. -/
private theorem abs_log_factorial_sub_le {n : ℕ} (hn : 1 ≤ n) :
    |log (n ! : ℝ) - (n * log n - n)| ≤ log n + 1 := by
  have hlow : (n : ℝ) * log n - n ≤ log (n ! : ℝ) := by
    have h := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h' := log_le_log (by positivity) h
    rw [log_exp, log_div (by positivity) (by positivity), log_pow] at h'
    linarith
  have hup : ∀ m : ℕ, 1 ≤ m → log (m ! : ℝ) ≤ (m + 1) * log m - m + 1 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
      have h := one_sub_inv_le_log_of_pos (x := ((m : ℝ) + 1) / m) (by positivity)
      rw [log_div (by positivity) hm0.ne', inv_div] at h
      have h1 : 1 ≤ ((m : ℝ) + 1) * (log (m + 1) - log m) := by
        have h2 := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ m + 1 by positivity)
        have h3 : ((m : ℝ) + 1) * (1 - m / (m + 1)) = 1 := by
          field_simp
          ring
        rwa [h3] at h2
      rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity),
        Nat.cast_add_one]
      linear_combination ih + h1
  rw [abs_le]
  have h := hup n hn
  have hlog : 0 ≤ log n := log_natCast_nonneg n
  constructor <;> linarith

private theorem sum_log_div {V : ℝ} (hV : V ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range n, log (((k : ℝ) + 1) / V) = log (n ! : ℝ) - n * log V := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, log_div (by positivity) hV, Nat.factorial_succ, Nat.cast_mul,
      log_mul (by positivity) (by positivity), Nat.cast_add_one]
    ring

/-- **The same for the logarithm** at the right ends of the intervals:
`V⁻¹ ∑_{k < ⌊xV⌋} log ((k+1)/V) → x log x - x`, uniformly in `x`. -/
theorem tendstoUniformlyOn_floorSum_log (b : ℝ) :
    TendstoUniformlyOn
      (fun V x => (∑ k ∈ Finset.range ⌊x * V⌋₊, log (((k : ℝ) + 1) / V)) / V)
      (fun x => x * log x - x) atTop (Icc 0 b) := by
  rcases lt_or_ge b 0 with hb | hb
  · rw [Icc_eq_empty hb.not_ge]
    exact tendstoUniformlyOn_empty
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hcont : Continuous fun x : ℝ => x * log x - x := continuous_mul_log.sub continuous_id
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc 0 b) hcont.continuousOn) (ε / 2)
    (half_pos hε)
  have h0 : Tendsto (fun V : ℝ => 1 / V) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have herr : Tendsto (fun V : ℝ => (log V + (log b + 1)) / V) atTop (𝓝 0) := by
    have h1 : Tendsto (fun V : ℝ => log V / V) atTop (𝓝 0) := by
      simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 := h1.add (h0.const_mul (log b + 1))
    rw [mul_zero, add_zero] at h2
    refine h2.congr fun V => ?_
    ring
  have habs : ∀ᶠ V : ℝ in atTop, |(log V + (log b + 1)) / V| < ε / 2 := by
    have := herr.abs
    rw [abs_zero] at this
    exact this.eventually_lt_const (half_pos hε)
  filter_upwards [h0.eventually_lt_const hδ, habs, eventually_gt_atTop 0]
    with V hVδ hVε hV0 x hx
  set n := ⌊x * V⌋₊ with hn
  have hnx : (n : ℝ) / V ≤ x := floor_div_le hx.1 hV0
  have hmem : (n : ℝ) / V ∈ Icc (0 : ℝ) b := ⟨by positivity, hnx.trans hx.2⟩
  have hclose : dist ((n : ℝ) / V * log (n / V) - n / V) (x * log x - x) < ε / 2 := by
    refine huc _ hmem x hx ?_
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hnx)]
    exact (sub_floor_div_le hV0).trans_lt hVδ
  have herr' : |(∑ k ∈ Finset.range n, log (((k : ℝ) + 1) / V)) / V
      - ((n : ℝ) / V * log (n / V) - n / V)| < ε / 2 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h, half_pos hε]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast h
    have hnV : (n : ℝ) ≤ b * V := (div_le_iff₀ hV0).1 (hnx.trans hx.2)
    have hb0 : 0 < b := pos_of_mul_pos_left (hn0.trans_le hnV) hV0.le
    have e : (∑ k ∈ Finset.range n, log (((k : ℝ) + 1) / V)) / V
        - ((n : ℝ) / V * log (n / V) - n / V)
        = (log (n ! : ℝ) - (n * log n - n)) / V := by
      rw [sum_log_div hV0.ne', log_div hn0.ne' hV0.ne']
      ring
    rw [e, abs_div, abs_of_pos hV0]
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ hV0.le) ((le_abs_self _).trans_lt hVε)
    refine (abs_log_factorial_sub_le h).trans ?_
    have := log_le_log hn0 hnV
    rw [log_mul hb0.ne' hV0.ne'] at this
    linarith
  rw [Real.dist_eq, abs_sub_comm]
  rw [Real.dist_eq] at hclose
  refine (abs_sub_le _ ((n : ℝ) / V * log (n / V) - n / V) _).trans_lt ?_
  linarith

end PhysicsMath.Mathematics
