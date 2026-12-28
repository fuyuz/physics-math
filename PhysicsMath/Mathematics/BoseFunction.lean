module

public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The Bose functions

`g_s(z) = ∑_{j ≥ 1} z^j / j^s`, the polylogarithm on the interval `[0, 1]`.

## Main results
- `strictMonoOn_boseFunction`, `continuousOn_boseFunction`
- `boseFunction_one`: `g_s(1) = ζ(s)`
- `exists_lt_boseFunction`: for `s ≤ 1` the function is unbounded as `z → 1`
- `existsUnique_boseFunction_eq`: `g_s(z) = y` has exactly one solution `z ∈ (0, 1)` for
  `0 < y < ζ(s)`, `s > 1`, and for every `y > 0` if `s ≤ 1`
- `hasSum_exp_neg_nat_mul`: `∑_{j ≥ 1} e^{-jx} = 1/(eˣ - 1)`
-/

@[expose] public section

open Real Filter Set
open scoped Topology

namespace PhysicsMath.Mathematics

/-- The **Bose function** `g_s(z) = ∑_{j ≥ 1} z^j / j^s`; the index is `j = n + 1`. It is zero if
the series does not converge. -/
noncomputable def boseFunction (s z : ℝ) : ℝ :=
  ∑' n : ℕ, z ^ (n + 1) / ((n : ℝ) + 1) ^ s

variable {s y z : ℝ}

/-- `∑_{j ≥ 1} e^{-jx} = 1/(eˣ - 1)` for `x > 0`. -/
theorem hasSum_exp_neg_nat_mul {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ => exp (-(((n : ℝ) + 1) * x))) (1 / (exp x - 1)) := by
  have h1 : exp (-x) < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  have h := (hasSum_geometric_of_lt_one (exp_pos _).le h1).mul_left (exp (-x))
  have hval : exp (-x) * (1 - exp (-x))⁻¹ = 1 / (exp x - 1) := by
    have h2 := (sub_pos.mpr (one_lt_exp_iff.mpr hx)).ne'
    have h3 := exp_ne_zero x
    rw [exp_neg]
    generalize exp x = e at h2 h3 ⊢
    field_simp
  rw [hval] at h
  refine h.congr_fun fun n => ?_
  rw [← exp_natCast_mul, ← exp_add]
  congr 1
  ring

/-- Summability of the series of `1/j^s` with the shifted index. -/
theorem summable_one_div_nat_succ_rpow (hs : 1 < s) :
    Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ s := by
  have h := (summable_nat_add_iff 1).mpr (summable_one_div_nat_rpow.mpr hs)
  simpa only [Nat.cast_add, Nat.cast_one] using h

private theorem one_le_succ_rpow (hs : 0 ≤ s) (n : ℕ) : 1 ≤ ((n : ℝ) + 1) ^ s :=
  one_le_rpow (le_add_of_nonneg_left (Nat.cast_nonneg n)) hs

private theorem term_nonneg (hz : 0 ≤ z) (n : ℕ) : 0 ≤ z ^ (n + 1) / ((n : ℝ) + 1) ^ s :=
  div_nonneg (pow_nonneg hz _) (rpow_nonneg (by positivity) _)

/-- The series converges for `0 ≤ z < 1` and `s ≥ 0`. -/
theorem summable_boseFunction (hs : 0 ≤ s) (hz : 0 ≤ z) (hz1 : z < 1) :
    Summable fun n : ℕ => z ^ (n + 1) / ((n : ℝ) + 1) ^ s := by
  refine Summable.of_nonneg_of_le (term_nonneg hz) (fun n => ?_)
    ((summable_geometric_of_lt_one hz hz1).mul_left z)
  rw [← pow_succ']
  exact div_le_self (pow_nonneg hz _) (one_le_succ_rpow hs n)

/-- The series converges on `[0, 1]` for `s > 1`. -/
theorem summable_boseFunction_of_one_lt (hs : 1 < s) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    Summable fun n : ℕ => z ^ (n + 1) / ((n : ℝ) + 1) ^ s :=
  Summable.of_nonneg_of_le (term_nonneg hz)
    (fun n => div_le_div_of_nonneg_right (pow_le_one₀ hz hz1) (rpow_nonneg (by positivity) _))
    (summable_one_div_nat_succ_rpow hs)

theorem boseFunction_zero (s : ℝ) : boseFunction s 0 = 0 := by
  simp [boseFunction]

/-- `g_s(1) = ζ(s)`. -/
theorem boseFunction_one (hs : 1 < s) : boseFunction s 1 = ∑' n : ℕ, 1 / (n : ℝ) ^ s := by
  rw [(summable_one_div_nat_rpow.mpr hs).tsum_eq_zero_add]
  simp [boseFunction, zero_rpow (zero_lt_one.trans hs).ne']

private theorem boseFunction_lt {w : ℝ} (hz : 0 ≤ z) (hzw : z < w)
    (h1 : Summable fun n : ℕ => z ^ (n + 1) / ((n : ℝ) + 1) ^ s)
    (h2 : Summable fun n : ℕ => w ^ (n + 1) / ((n : ℝ) + 1) ^ s) :
    boseFunction s z < boseFunction s w := by
  refine h1.tsum_lt_tsum (i := 0) (fun n => ?_) ?_ h2
  · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hz hzw.le _)
      (rpow_nonneg (by positivity) _)
  · simpa using hzw

/-- `g_s` increases strictly on `[0, 1)` for `s ≥ 0`. -/
theorem strictMonoOn_boseFunction (hs : 0 ≤ s) : StrictMonoOn (boseFunction s) (Ico 0 1) :=
  fun _ hz _ hw h => boseFunction_lt hz.1 h (summable_boseFunction hs hz.1 hz.2)
    (summable_boseFunction hs hw.1 hw.2)

/-- `g_s` increases strictly on `[0, 1]` for `s > 1`. -/
theorem strictMonoOn_boseFunction_of_one_lt (hs : 1 < s) :
    StrictMonoOn (boseFunction s) (Icc 0 1) :=
  fun _ hz _ hw h => boseFunction_lt hz.1 h (summable_boseFunction_of_one_lt hs hz.1 hz.2)
    (summable_boseFunction_of_one_lt hs hw.1 hw.2)

/-- `g_s` is continuous on `[0, r]` for `r < 1` and `s ≥ 0`. -/
theorem continuousOn_boseFunction {r : ℝ} (hs : 0 ≤ s) (hr : r < 1) :
    ContinuousOn (boseFunction s) (Icc 0 r) := by
  rcases lt_or_ge r 0 with h | h
  · rw [Icc_eq_empty (not_le.mpr h)]
    exact continuousOn_empty _
  refine continuousOn_tsum (u := fun n : ℕ => r ^ (n + 1) / ((n : ℝ) + 1) ^ s)
    (fun n => ((continuous_pow _).div_const _).continuousOn) (summable_boseFunction hs h hr)
    fun n z hz => ?_
  rw [norm_of_nonneg (term_nonneg hz.1 n)]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hz.1 hz.2 _) (rpow_nonneg (by positivity) _)

/-- `g_s` is continuous on `[0, 1]` for `s > 1`. -/
theorem continuousOn_boseFunction_of_one_lt (hs : 1 < s) :
    ContinuousOn (boseFunction s) (Icc 0 1) := by
  refine continuousOn_tsum (fun n => ((continuous_pow _).div_const _).continuousOn)
    (summable_one_div_nat_succ_rpow hs) fun n z hz => ?_
  rw [norm_of_nonneg (term_nonneg hz.1 n)]
  exact div_le_div_of_nonneg_right (pow_le_one₀ hz.1 hz.2) (rpow_nonneg (by positivity) _)

/-- **For `s ≤ 1` the Bose function is unbounded** on `(0, 1)`. -/
theorem exists_lt_boseFunction (hs0 : 0 ≤ s) (hs : s ≤ 1) (C : ℝ) :
    ∃ z ∈ Ioo (0 : ℝ) 1, C < boseFunction s z := by
  obtain ⟨N, hN⟩ := (tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop C).exists
  have h1 : C < ∑ n ∈ Finset.range N, (1 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ s := by
    refine hN.trans_le (Finset.sum_le_sum fun n _ => ?_)
    rw [one_pow]
    refine one_div_le_one_div_of_le (rpow_pos_of_pos (by positivity) _) ?_
    exact (rpow_le_rpow_of_exponent_le (le_add_of_nonneg_left (Nat.cast_nonneg n)) hs).trans_eq
      (rpow_one _)
  have hc : Continuous fun z : ℝ => ∑ n ∈ Finset.range N, z ^ (n + 1) / ((n : ℝ) + 1) ^ s :=
    continuous_finsetSum _ fun n _ => (continuous_pow _).div_const _
  have h2 : ∀ᶠ z in 𝓝[<] (1 : ℝ), C < ∑ n ∈ Finset.range N, z ^ (n + 1) / ((n : ℝ) + 1) ^ s :=
    nhdsWithin_le_nhds (hc.continuousAt.eventually_const_lt h1)
  obtain ⟨z, hz, hz'⟩ := (h2.and (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
  exact ⟨z, hz', hz.trans_le ((summable_boseFunction hs0 hz'.1.le hz'.2).sum_le_tsum _
    fun n _ => term_nonneg hz'.1.le n)⟩

/-- **The equation `g_s(z) = y` has exactly one solution** in `(0, 1)`, provided that `y` is below
`ζ(s)` in the case `s > 1`. -/
theorem existsUnique_boseFunction_eq (hs : 0 ≤ s) (hy : 0 < y)
    (h : 1 < s → y < boseFunction s 1) : ∃! z, z ∈ Ioo (0 : ℝ) 1 ∧ boseFunction s z = y := by
  have hex : ∃ z ∈ Ioo (0 : ℝ) 1, boseFunction s z = y := by
    rcases lt_or_ge 1 s with h1 | h1
    · have := intermediate_value_Ioo zero_le_one (continuousOn_boseFunction_of_one_lt h1)
      exact this ⟨by rwa [boseFunction_zero], h h1⟩
    · obtain ⟨w, hw, hyw⟩ := exists_lt_boseFunction hs h1 y
      obtain ⟨z, hz, hzy⟩ := intermediate_value_Ioo hw.1.le (continuousOn_boseFunction hs hw.2)
        ⟨by rwa [boseFunction_zero], hyw⟩
      exact ⟨z, ⟨hz.1, hz.2.trans hw.2⟩, hzy⟩
  obtain ⟨z, hz, hzy⟩ := hex
  refine ⟨z, ⟨hz, hzy⟩, fun w hw => ?_⟩
  exact (strictMonoOn_boseFunction hs).injOn ⟨hw.1.1.le, hw.1.2⟩ ⟨hz.1.le, hz.2⟩
    (hw.2.trans hzy.symm)

end PhysicsMath.Mathematics
