module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The function `ln (1 + x) - x/(1 + x)` and its ratio to `x`

It is positive and grows without bound for `x > 0`; its ratio to `x` grows up to a single maximum,
between `21/10` and `22/10`, and then falls to zero. Pure analysis; no physical assumption is used.

## Main results
- `logSubRatio_pos`, `tendsto_logSubRatio_atTop`
- `exists_logSubRatio_div_max`
- `tendsto_logSubRatio_div_atTop`
-/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace PhysicsMath.Mathematics

/-- `ln (1 + x) - x/(1 + x)`. -/
noncomputable def logSubRatio (x : ℝ) : ℝ := log (1 + x) - x / (1 + x)

@[simp]
theorem logSubRatio_zero : logSubRatio 0 = 0 := by simp [logSubRatio]

theorem hasDerivAt_logSubRatio {x : ℝ} (hx : -1 < x) :
    HasDerivAt logSubRatio (x / (1 + x) ^ 2) x := by
  have h1 : 1 + x ≠ 0 := by linarith
  have h := (((hasDerivAt_id' x).const_add 1).log h1).sub
    ((hasDerivAt_id' x).fun_div ((hasDerivAt_id' x).const_add 1) h1)
  refine h.congr_deriv ?_
  field_simp
  ring

theorem continuousOn_logSubRatio : ContinuousOn logSubRatio (Ioi (-1)) := fun _ hx =>
  (hasDerivAt_logSubRatio hx).continuousAt.continuousWithinAt

theorem strictMonoOn_logSubRatio : StrictMonoOn logSubRatio (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (continuousOn_logSubRatio.mono (Ici_subset_Ioi.2 (by norm_num))) fun x hx => ?_
  rw [interior_Ici, mem_Ioi] at hx
  rw [(hasDerivAt_logSubRatio (by linarith)).deriv]
  positivity

theorem logSubRatio_pos {x : ℝ} (hx : 0 < x) : 0 < logSubRatio x :=
  logSubRatio_zero ▸ strictMonoOn_logSubRatio self_mem_Ici hx.le hx

theorem tendsto_logSubRatio_atTop : Tendsto logSubRatio atTop atTop := by
  have h : Tendsto (fun x : ℝ => log (1 + x) + -1) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 1 tendsto_id))
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [eventually_ge_atTop 0] with x hx
  have : x / (1 + x) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  rw [logSubRatio]
  linarith

theorem tendsto_logSubRatio_div_atTop :
    Tendsto (fun x => logSubRatio x / x) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => log (1 + x) / x) atTop (𝓝 0) := by
    have h1 := (isLittleO_log_id_atTop.comp_tendsto
      (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun x : ℝ => (1 + x) / x) atTop (𝓝 1) := by
      have h3 : Tendsto (fun x : ℝ => x⁻¹ + 1) atTop (𝓝 (0 + 1)) :=
        tendsto_inv_atTop_zero.add_const 1
      rw [zero_add] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      field_simp
    have h4 := h1.mul h2
    rw [zero_mul] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have : 1 + x ≠ 0 := by linarith
    simp only [Function.comp_apply, id_eq]
    field_simp
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_gt_atTop 0] with x hx
    exact div_nonneg (logSubRatio_pos hx).le hx.le
  · filter_upwards [eventually_gt_atTop 0] with x hx
    refine div_le_div_of_nonneg_right (sub_le_self _ (div_nonneg hx.le (by linarith))) hx.le

/-- The numerator of the derivative of `logSubRatio x / x`. -/
private noncomputable def slopeNum (x : ℝ) : ℝ := x ^ 2 / (1 + x) ^ 2 - logSubRatio x

private theorem hasDerivAt_slopeNum {x : ℝ} (hx : -1 < x) :
    HasDerivAt slopeNum (x * (1 - x) / (1 + x) ^ 3) x := by
  have h1 : 1 + x ≠ 0 := by linarith
  have h := ((hasDerivAt_pow 2 x).fun_div (((hasDerivAt_id' x).const_add 1).fun_pow 2)
    (pow_ne_zero 2 h1)).sub (hasDerivAt_logSubRatio hx)
  refine h.congr_deriv ?_
  push_cast
  field_simp
  ring

private theorem continuousOn_slopeNum : ContinuousOn slopeNum (Ioi (-1)) := fun _ hx =>
  (hasDerivAt_slopeNum hx).continuousAt.continuousWithinAt

private theorem slopeNum_pos_of_le_one {x : ℝ} (hx : 0 < x) (h1 : x ≤ 1) : 0 < slopeNum x := by
  have h : StrictMonoOn slopeNum (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (continuousOn_slopeNum.mono fun y hy =>
      lt_of_lt_of_le (by norm_num) hy.1) fun y hy => ?_
    rw [interior_Icc] at hy
    rw [(hasDerivAt_slopeNum (by linarith [hy.1])).deriv]
    have := sub_pos.2 hy.2
    have := hy.1
    positivity
  have h0 : slopeNum 0 = 0 := by simp [slopeNum]
  exact h0 ▸ h ⟨le_rfl, zero_le_one⟩ ⟨hx.le, h1⟩ hx

private theorem strictAntiOn_slopeNum : StrictAntiOn slopeNum (Ici 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 1) (continuousOn_slopeNum.mono fun y hy =>
    lt_of_lt_of_le (by norm_num) (mem_Ici.1 hy)) fun y hy => ?_
  rw [interior_Ici, mem_Ioi] at hy
  rw [(hasDerivAt_slopeNum (by linarith)).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith))
    (pow_pos (by linarith) 3)

private theorem slopeNum_low : 0 < slopeNum (21 / 10) := by
  have h : log (1 + 21 / 10) < (21 / 10) ^ 2 / (1 + 21 / 10) ^ 2 + 21 / 10 / (1 + 21 / 10) := by
    rw [log_lt_iff_lt_exp (by norm_num)]
    refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num) 10)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [slopeNum, logSubRatio]
  linarith

private theorem slopeNum_high : slopeNum (22 / 10) < 0 := by
  have h : (22 / 10) ^ 2 / (1 + 22 / 10) ^ 2 + 22 / 10 / (1 + 22 / 10) < log (1 + 22 / 10) := by
    have hy : (22 / 10) ^ 2 / (1 + 22 / 10) ^ 2 + 22 / 10 / (1 + 22 / 10) = (1 : ℝ) + 41 / 256 := by
      norm_num
    have h1 := exp_bound' (x := 41 / 256) (by norm_num) (by norm_num) (n := 5) (by norm_num)
    have h2 : exp (41 / 256) < 1.1745 := by
      refine lt_of_le_of_lt h1 ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    rw [hy, lt_log_iff_exp_lt (by norm_num), exp_add]
    refine lt_of_lt_of_le (mul_lt_mul'' exp_one_lt_d9 h2 (exp_pos _).le (exp_pos _).le) ?_
    norm_num
  rw [slopeNum, logSubRatio]
  linarith

private theorem hasDerivAt_logSubRatio_div {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x => logSubRatio x / x) (slopeNum x / x ^ 2) x := by
  refine ((hasDerivAt_logSubRatio (by linarith)).fun_div (hasDerivAt_id' x)
    hx.ne').congr_deriv ?_
  rw [slopeNum]
  ring

/-- **A single maximum**: `logSubRatio x / x` increases up to a point between `21/10` and `22/10`
and decreases after it. -/
theorem exists_logSubRatio_div_max :
    ∃ c ∈ Ioo (21 / 10 : ℝ) (22 / 10), StrictMonoOn (fun x => logSubRatio x / x) (Ioc 0 c)
      ∧ StrictAntiOn (fun x => logSubRatio x / x) (Ici c) := by
  obtain ⟨c, hc, h0⟩ := intermediate_value_Ioo' (show (21 / 10 : ℝ) ≤ 22 / 10 by norm_num)
    (continuousOn_slopeNum.mono fun y hy => lt_of_lt_of_le (by norm_num) hy.1)
    ⟨slopeNum_high, slopeNum_low⟩
  have hc1 : 1 < c := lt_trans (by norm_num) hc.1
  have hc0 : 0 < c := by linarith
  have hcont : ContinuousOn (fun x => logSubRatio x / x) (Ioi 0) := fun x hx =>
    (hasDerivAt_logSubRatio_div hx).continuousAt.continuousWithinAt
  refine ⟨c, hc, ?_, ?_⟩
  · refine strictMonoOn_of_deriv_pos (convex_Ioc 0 c) (hcont.mono Ioc_subset_Ioi_self)
      fun x hx => ?_
    rw [interior_Ioc] at hx
    rw [(hasDerivAt_logSubRatio_div hx.1).deriv]
    refine div_pos ?_ (pow_pos hx.1 2)
    rcases le_or_gt x 1 with h | h
    · exact slopeNum_pos_of_le_one hx.1 h
    · exact h0 ▸ strictAntiOn_slopeNum h.le hc1.le hx.2
  · refine strictAntiOn_of_deriv_neg (convex_Ici c)
      (hcont.mono fun y hy => lt_of_lt_of_le hc0 hy) fun x hx => ?_
    rw [interior_Ici, mem_Ioi] at hx
    have hx0 : 0 < x := hc0.trans hx
    rw [(hasDerivAt_logSubRatio_div hx0).deriv]
    exact div_neg_of_neg_of_pos (h0 ▸ strictAntiOn_slopeNum hc1.le (hc1.trans hx).le hx)
      (pow_pos hx0 2)

end PhysicsMath.Mathematics
