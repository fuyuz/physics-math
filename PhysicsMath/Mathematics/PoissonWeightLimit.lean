module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import PhysicsMath.Mathematics.BirchPoint

/-!
# How fast the Poisson weight of a large number vanishes

For the Poisson distribution of mean `V a` the probability of the value `⌊V c⌋` is of order
`e^{-V (c (log (c/a) - 1) + a)}` for large `V`. The proof uses Stirling's formula.

## Main results
- `abs_log_factorial_sub_le`, `tendsto_log_factorial_floor_sub_div`: Stirling's formula with
  its error
- `tendsto_neg_log_poissonWeight_div`:
  `-(1/V) log (e^{-Va} (Va)^k/k!) → c (log (c/a) - 1) + a` for `k = ⌊V c⌋` and `V → ∞`
-/

@[expose] public section

open Filter Real Stirling
open scoped Topology Nat

namespace PhysicsMath.Mathematics

/-- Stirling's formula with an error of the order of a logarithm. -/
theorem abs_log_factorial_sub_le (k : ℕ) :
    |log k ! - (k * log k - k)| ≤ log (stirlingSeq 1) + log 2 + log (k + 1) := by
  have h1 : 0 ≤ log (stirlingSeq 1) := by
    have hpi : (1 : ℝ) ≤ √π := by
      rw [one_le_sqrt]
      linarith [two_le_pi]
    exact log_nonneg (hpi.trans (sqrt_pi_le_stirlingSeq one_ne_zero))
  have h2 : 0 ≤ log 2 := log_nonneg one_le_two
  have hk1 : 0 ≤ log (k + 1) := log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [Nat.factorial_zero, Nat.cast_one, log_one, Nat.cast_zero, zero_mul, sub_zero,
      abs_zero, zero_add, add_zero]
    exact add_nonneg h1 h2
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
  have hlog : 0 ≤ log k := log_nonneg hk'
  have hlow : (k : ℝ) * log k - k ≤ log k ! := by
    have h := le_log_factorial_stirling hk
    have h3 : 0 ≤ log (2 * π) := log_nonneg (by linarith [two_le_pi])
    linarith
  have hup : log k ! ≤ log (stirlingSeq 1) + log (2 * k) / 2 + (k * log k - k) := by
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    have hle : stirlingSeq (n + 1) ≤ stirlingSeq 1 := stirlingSeq'_antitone (Nat.zero_le n)
    have hpos : 0 < stirlingSeq (n + 1) :=
      (sqrt_pos.2 pi_pos).trans_le (sqrt_pi_le_stirlingSeq n.succ_ne_zero)
    have h := log_le_log hpos hle
    have hf : (0 : ℝ) < (n + 1) ! := by exact_mod_cast (n + 1).factorial_pos
    have hs : (0 : ℝ) < √(2 * (n + 1 : ℕ)) := sqrt_pos.2 (mul_pos two_pos hk0)
    have hp : (0 : ℝ) < ((n + 1 : ℕ) / exp 1) ^ (n + 1) := pow_pos (div_pos hk0 (exp_pos _)) _
    rw [stirlingSeq, log_div hf.ne' (mul_pos hs hp).ne', log_mul hs.ne' hp.ne',
      log_sqrt (mul_nonneg zero_le_two hk0.le), log_pow, log_div hk0.ne' (exp_ne_zero _),
      log_exp] at h
    linarith
  have hlast : log (2 * k) / 2 ≤ log 2 + log (k + 1) := by
    rw [log_mul two_ne_zero hk0.ne']
    have h3 := log_le_log hk0 (le_add_of_nonneg_right zero_le_one : (k : ℝ) ≤ k + 1)
    linarith
  rw [abs_of_nonneg (sub_nonneg.2 hlow)]
  linarith

/-- The error of Stirling's formula for `⌊V c⌋!` is negligible against `V`. -/
theorem tendsto_log_factorial_floor_sub_div {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun V : ℝ => (log ⌊V * c⌋₊ ! - (⌊V * c⌋₊ * log ⌊V * c⌋₊ - ⌊V * c⌋₊)) / V)
      atTop (𝓝 0) := by
  set A : ℝ := log (stirlingSeq 1) + log 2 + log (c + 1) with hA
  have hbound : Tendsto (fun V : ℝ => A / V + log V / V) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_id).add
      isLittleO_log_id_atTop.tendsto_div_nhds_zero
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [eventually_ge_atTop 1] with V hV
  have hV0 : 0 < V := one_pos.trans_le hV
  rw [norm_div, Real.norm_of_nonneg hV0.le, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hV0.le
  refine (abs_log_factorial_sub_le _).trans ?_
  have hle : (⌊V * c⌋₊ : ℝ) + 1 ≤ (c + 1) * V := by
    have h := Nat.floor_le (mul_nonneg hV0.le hc)
    linarith
  have h := log_le_log (by positivity) hle
  rw [log_mul (by positivity) hV0.ne'] at h
  linarith

/-- **The rate at which the Poisson weight of a large number vanishes**: for `a > 0`, `c ≥ 0` and
`k = ⌊V c⌋`, `-(1/V) log (e^{-Va} (Va)^k / k!) → c (log c - log a - 1) + a` as `V → ∞`. -/
theorem tendsto_neg_log_poissonWeight_div {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    Tendsto (fun V : ℝ => -log (exp (-(V * a)) * (V * a) ^ ⌊V * c⌋₊ / ⌊V * c⌋₊ !) / V) atTop
      (𝓝 (relEntropyTerm a c)) := by
  set k : ℝ → ℕ := fun V => ⌊V * c⌋₊ with hk
  set e : ℝ → ℝ := fun V => log (k V) ! - (k V * log (k V) - k V) with he
  have hratio : Tendsto (fun V => (k V : ℝ) / V) atTop (𝓝 c) := by
    simpa only [hk, mul_comm c] using tendsto_nat_floor_mul_div_atTop (R := ℝ) hc
  have hmain := ((continuous_relEntropyTerm a).tendsto c).comp hratio
  have herr : Tendsto (fun V => e V / V) atTop (𝓝 0) := tendsto_log_factorial_floor_sub_div hc
  have hsum := hmain.add herr
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with V hV
  have hVa : 0 < V * a := mul_pos hV ha
  have hf : (0 : ℝ) < (k V) ! := by exact_mod_cast (k V).factorial_pos
  have hlog : (k V : ℝ) * log ((k V : ℝ) / V) = k V * (log (k V) - log V) := by
    rcases eq_or_ne (k V) 0 with h | h
    · simp [h]
    rw [log_div (Nat.cast_ne_zero.2 h) hV.ne']
  simp only [Function.comp_apply]
  rw [log_div (mul_pos (exp_pos _) (pow_pos hVa _)).ne' hf.ne',
    log_mul (exp_pos _).ne' (pow_pos hVa _).ne', log_exp, log_pow, log_mul hV.ne' ha.ne',
    relEntropyTerm, he]
  field_simp
  linear_combination hlog

end PhysicsMath.Mathematics
