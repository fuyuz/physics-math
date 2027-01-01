module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.NumberTheory.ZetaValues
public import PhysicsMath.Mathematics.BoseFunction

/-!
# The dilogarithm on the interval `[0, 1]`

`Li₂(z) = ∑_{j ≥ 1} z^j / j²`, the Bose function of order two. Pure mathematics; no physical
assumption is used.

## Main results
- `hasDerivAt_dilog`: `Li₂'(z) = -ln(1-z)/z`
- `hasDerivAt_log_mul_log_sub_dilog`: an antiderivative of `ln(K - u)/u`
- `dilog_add_dilog_one_sub`: Euler's reflection `Li₂(z) + Li₂(1-z) = π²/6 - ln z ln(1-z)`

## References
- L. Euler, *Institutiones calculi integralis* (1768)
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Real Set Filter
open scoped Topology

/-- The **dilogarithm** `Li₂(z) = ∑_{j ≥ 1} z^j / j²`, used here for `0 ≤ z ≤ 1`. -/
noncomputable def dilog (z : ℝ) : ℝ := boseFunction 2 z

theorem dilog_zero : dilog 0 = 0 := boseFunction_zero 2

/-- `Li₂(1) = π²/6`. -/
theorem dilog_one : dilog 1 = π ^ 2 / 6 := by
  rw [dilog, boseFunction_one one_lt_two, ← hasSum_zeta_two.tsum_eq]
  exact tsum_congr fun n => by rw [rpow_two]

theorem continuousOn_dilog : ContinuousOn dilog (Icc 0 1) :=
  continuousOn_boseFunction_of_one_lt one_lt_two

/-- **The derivative** `Li₂'(z) = -ln(1-z)/z`. -/
theorem hasDerivAt_dilog {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt dilog (-log (1 - z) / z) z := by
  obtain ⟨r, hzr, hr1⟩ := exists_between hz.2
  have hr0 : 0 < r := hz.1.trans hzr
  have hterm : ∀ (n : ℕ) (y : ℝ), HasDerivAt
      (fun y : ℝ => y ^ (n + 1) / ((n : ℝ) + 1) ^ (2 : ℝ)) (y ^ n / ((n : ℝ) + 1)) y := by
    intro n y
    refine ((hasDerivAt_pow (n + 1) y).div_const _).congr_deriv ?_
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [rpow_two, Nat.add_sub_cancel]
    push_cast
    field_simp
  have hmem : z ∈ Ioo (-r) r := ⟨by linarith [hz.1], hzr⟩
  have h := hasDerivAt_tsum_of_isPreconnected (t := Ioo (-r) r) (y₀ := z)
    (summable_geometric_of_lt_one hr0.le hr1) isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => hterm n y) (fun n y hy => ?_) hmem
    (summable_boseFunction zero_le_two hz.1.le hz.2) hmem
  · refine h.congr_deriv ?_
    have hlog := (hasSum_pow_div_log_of_abs_lt_one (abs_lt.2 ⟨by linarith [hz.1], hz.2⟩)).div_const
      z
    refine (tsum_congr fun n => ?_).trans hlog.tsum_eq
    have := hz.1.ne'
    rw [pow_succ]
    field_simp
  · rw [norm_div, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    refine (div_le_self (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg n))).trans ?_
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨hy.1.le, hy.2.le⟩) _

/-- An antiderivative of `ln(K - u)/u`. -/
theorem hasDerivAt_log_mul_log_sub_dilog {K u : ℝ} (hu : 0 < u) (huK : u < K) :
    HasDerivAt (fun u => log K * log u - dilog (u / K)) (log (K - u) / u) u := by
  have hK : 0 < K := hu.trans huK
  have hw : u / K ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hu hK, (div_lt_one hK).2 huK⟩
  refine (((hasDerivAt_log hu.ne').const_mul (log K)).sub
    ((hasDerivAt_dilog hw).comp u ((hasDerivAt_id u).div_const K))).congr_deriv ?_
  have := hu.ne'
  have := hK.ne'
  rw [one_sub_div hK.ne', log_div (sub_pos.2 huK).ne' hK.ne']
  field_simp
  ring

/-- `ln z ln(1-z)` tends to zero as `z → 0` from above. -/
theorem tendsto_log_mul_log_one_sub :
    Tendsto (fun z : ℝ => log z * log (1 - z)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : HasDerivAt (fun z : ℝ => log (1 - z)) (-1) 0 := by
    refine (((hasDerivAt_id (0 : ℝ)).const_sub 1).log (by norm_num)).congr_deriv ?_
    norm_num
  have h2 : Tendsto (fun z : ℝ => log (1 - z) / z) (𝓝[>] 0) (𝓝 (-1)) := by
    refine (h1.tendsto_slope.mono_left (nhdsWithin_mono _ fun z hz => ne_of_gt hz)).congr'
      (Eventually.of_forall fun z => ?_)
    rw [slope_def_field, sub_zero, log_one, sub_zero, sub_zero]
  have h3 : Tendsto (fun z : ℝ => log z * z) (𝓝[>] 0) (𝓝 0) := by
    have := (continuous_mul_log.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rw [zero_mul] at this
    simpa only [mul_comm] using this
  have h := h3.mul h2
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have : z ≠ 0 := ne_of_gt hz
  field_simp

/-- **Euler's reflection**: `Li₂(z) + Li₂(1-z) = π²/6 - ln z ln(1-z)` for `0 < z < 1`. -/
theorem dilog_add_dilog_one_sub {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    dilog z + dilog (1 - z) = π ^ 2 / 6 - log z * log (1 - z) := by
  set F : ℝ → ℝ := fun z => dilog z + dilog (1 - z) + log z * log (1 - z) with hF
  have hd : ∀ w ∈ Ioo (0 : ℝ) 1, HasDerivAt F 0 w := by
    intro w hw
    have hw0 : w ≠ 0 := hw.1.ne'
    have hw1 : 1 - w ≠ 0 := (sub_pos.2 hw.2).ne'
    have h1w : 1 - w ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.2 hw.2, by linarith [hw.1]⟩
    have hs : HasDerivAt (fun w : ℝ => 1 - w) (-1) w := (hasDerivAt_id w).const_sub 1
    have hA := hasDerivAt_dilog hw
    have hB := (hasDerivAt_dilog h1w).comp w hs
    have hC := (hasDerivAt_log hw0).mul (hs.log hw1)
    refine ((hA.add hB).add hC).congr_deriv ?_
    rw [sub_sub_cancel]
    field_simp
    ring
  have hconst : ∀ w ∈ Ioo (0 : ℝ) 1, F w = F z := fun w hw =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x hx).deriv) hw hz
  have hlim : Tendsto F (𝓝[>] 0) (𝓝 (π ^ 2 / 6)) := by
    have h1 : Tendsto dilog (𝓝[>] 0) (𝓝 0) := by
      have := (continuousOn_dilog 0 (left_mem_Icc.2 zero_le_one)).tendsto.mono_left
        (nhdsWithin_le_of_mem (Icc_mem_nhdsGT (zero_lt_one' ℝ)))
      rwa [dilog_zero] at this
    have h2 : Tendsto (fun w => dilog (1 - w)) (𝓝[>] 0) (𝓝 (π ^ 2 / 6)) := by
      rw [← dilog_one]
      refine (continuousOn_dilog 1 (right_mem_Icc.2 zero_le_one)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have : Tendsto (fun w : ℝ => 1 - w) (𝓝 0) (𝓝 (1 - 0)) := tendsto_const_nhds.sub tendsto_id
        rw [sub_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with w hw
        exact ⟨by linarith [hw.2], by linarith [hw.1]⟩
    have h := (h1.add h2).add tendsto_log_mul_log_one_sub
    rwa [zero_add, add_zero] at h
  have hFz : F z = π ^ 2 / 6 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with w hw
    exact (hconst w hw).symm
  rw [hF] at hFz
  exact eq_sub_of_add_eq hFz

end PhysicsMath.Mathematics
