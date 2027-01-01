module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.ClosedRiccatiExistence

/-!
# The mean of a closed Riccati solution and a map of the upper half-plane into itself

For `z` in the upper half-plane let `r` be the closed solution of `r' = z M - k (r + r²)` on
`[0, ℓ]` (`ClosedRiccati.lean`), and let `κ = 1/2 + ∫ k r / ∫ k`. This is the exponent of Floquet of
the equation `φ'' = (1/4 + z M/k) φ` in the time `∫ k`. Here it is shown that `H z = κ²` is a
holomorphic map of the upper half-plane into itself with the boundary value `1/4` and the slope
`∫ M / ∫ k` at `z = 0`.

Since `Im H = 2 Re κ Im κ`, it is enough that `Re κ` and `Im κ` are positive; the first one is half
of the mean of `Im z M / Im r`. To show that `κ` is holomorphic, the difference quotients of `r`
with respect to `z` are compared with each other: their difference is a closed solution of a linear
equation, so it is bounded by the distance of the two points (`ClosedRiccati.lean`). Pure
mathematics; no physical assumption is used.

## Main results
- `differentiableOn_integral_closedRiccati`: **`∫ k r` is a holomorphic function of `z`**
- `exists_floquetMap`: **the map `H`** with its value and its slope at `0`
-/

@[expose] public section

open Complex Set Filter
open scoped Topology

namespace PhysicsMath.Mathematics

variable {k M : ℝ → ℝ} {z : ℂ} {ℓ : ℝ} {r : ℝ → ℂ}

/-- A continuous function is bounded by a multiple of a positive one on an interval. -/
private theorem exists_le_mul {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 ℓ))
    (hg : ContinuousOn g (Icc 0 ℓ)) (hg0 : ∀ x ∈ Icc 0 ℓ, 0 < g x) :
    ∃ c, 0 < c ∧ ∀ x ∈ Icc 0 ℓ, f x ≤ c * g x := by
  obtain ⟨c, hc⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.div hg fun x hx => (hg0 x hx).ne')
  refine ⟨max c 1, lt_max_of_lt_right one_pos, fun x hx => ?_⟩
  rw [← div_le_iff₀ (hg0 x hx)]
  exact ((le_abs_self _).trans (hc x hx)).trans (le_max_left _ _)

section Holomorphic

variable {R : ℂ → ℝ → ℂ}

/-- The imaginary part of an exponent in the half-disk around `z`. -/
private theorem half_le_im {w : ℂ} (hw : ‖w - z‖ ≤ z.im / 2) : z.im / 2 ≤ w.im := by
  have h1 := (abs_le.1 ((abs_im_le_norm (w - z)).trans hw)).1
  rw [sub_im] at h1
  linarith

/-- Close to `z` the solution is at most twice as high as at `z`. -/
private theorem im_le_two_mul (hR : ∀ z : ℂ, 0 < z.im → IsClosedRiccati ℓ k M z (R z)) (hℓ : 0 < ℓ)
    (hM : ∀ x ∈ Icc 0 ℓ, 0 < M x) (hz : 0 < z.im) {w : ℂ} (hw : ‖w - z‖ ≤ z.im / 2) {x : ℝ}
    (hx : x ∈ Icc 0 ℓ) : (R w x).im ≤ 2 * (R z x).im := by
  have h1 := half_le_im hw
  have hw0 : 0 < w.im := by linarith
  have h2 := (hR w hw0).normSq_sub_mul_im_le (hR z hz) hℓ hM hw0 hz hx
  have h3 := (hR w hw0).im_pos x hx
  have h4 := (hR z hz).im_pos x hx
  have h5 : normSq (w - z) ≤ (z.im / 2) ^ 2 := by
    rw [normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hw 2
  have h6 : ((R w x).im - (R z x).im) ^ 2 ≤ normSq (R w x - R z x) := by
    rw [normSq_apply, sub_im]
    nlinarith [sq_nonneg (R w x - R z x).re]
  have h7 : ((R w x).im - (R z x).im) ^ 2 * (z.im ^ 2 / 2)
      ≤ (R w x).im * (R z x).im / 2 * (z.im ^ 2 / 2) :=
    calc ((R w x).im - (R z x).im) ^ 2 * (z.im ^ 2 / 2)
        ≤ normSq (R w x - R z x) * (w.im * z.im) :=
          mul_le_mul h6 (by nlinarith) (by positivity) (normSq_nonneg _)
      _ ≤ normSq (w - z) * ((R w x).im * (R z x).im) := h2
      _ ≤ (z.im / 2) ^ 2 * ((R w x).im * (R z x).im) :=
          mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = _ := by ring
  have h8 := le_of_mul_le_mul_right h7 (by positivity)
  by_contra! h9
  nlinarith [mul_pos (sub_pos.2 h9) (show 0 < (R w x).im - (R z x).im / 2 by linarith)]

/-- **The difference quotients of the solutions depend continuously on the exponent.** -/
private theorem exists_normSq_slope_sub_le
    (hR : ∀ z : ℂ, 0 < z.im → IsClosedRiccati ℓ k M z (R z)) (hℓ : 0 < ℓ)
    (hk : Continuous k) (hM : Continuous M) (hk0 : ∀ x ∈ Icc 0 ℓ, 0 < k x)
    (hM0 : ∀ x ∈ Icc 0 ℓ, 0 < M x) (hz : 0 < z.im) :
    ∃ L, 0 ≤ L ∧ ∀ w v, w ≠ z → v ≠ z → ‖w - z‖ ≤ z.im / 2 → ‖v - z‖ ≤ z.im / 2 →
      ∀ x ∈ Icc 0 ℓ, normSq ((R w x - R z x) / (w - z) - (R v x - R z x) / (v - z))
        ≤ L * normSq (w - v) := by
  obtain ⟨K, hK0, hK⟩ := exists_le_mul hk.continuousOn hM.continuousOn hM0
  obtain ⟨B, hB0, hB⟩ := exists_le_mul (ℓ := ℓ) (continuous_im.comp_continuousOn
    (hR z hz).continuousOn) continuousOn_const fun _ _ => one_pos
  simp only [mul_one, Function.comp_apply] at hB
  set m := z.im with hm
  refine ⟨256 * K ^ 2 * B ^ 6 / m ^ 6, by positivity, fun w v hwz hvz hw hv x hx => ?_⟩
  have hw1 := half_le_im hw
  have hv1 := half_le_im hv
  rw [← hm] at hw1 hv1
  have hw0 : 0 < w.im := by linarith
  have hv0 : 0 < v.im := by linarith
  have hwz' := sub_ne_zero.2 hwz
  have hvz' := sub_ne_zero.2 hvz
  have hY : ∀ {w}, ‖w - z‖ ≤ m / 2 → ∀ x ∈ Icc 0 ℓ, (R w x).im ≤ 2 * B := fun hw x hx =>
    (im_le_two_mul hR hℓ hM0 hz hw hx).trans (by linarith [hB x hx])
  have h1 := (hR z hz).normSq_le_mul (hR w hw0) hℓ hM0 hz hw0
    (E := fun x => (R w x - R z x) / (w - z) - (R v x - R z x) / (v - z))
    (h := fun x => -(k x * (R w x - R v x) * ((R v x - R z x) / (v - z))))
    (C := 128 * K ^ 2 * B ^ 4 / m ^ 6 * normSq (w - v)) (fun x hx => ?_)
    (by rw [(hR w hw0).closed, (hR v hv0).closed, (hR z hz).closed]) (fun x hx => ?_) hx
  · refine h1.trans ?_
    have h2 := (hR z hz).im_pos x hx
    have h3 := (hR w hw0).im_pos x hx
    calc 128 * K ^ 2 * B ^ 4 / m ^ 6 * normSq (w - v) * ((R z x).im * (R w x).im)
        ≤ 128 * K ^ 2 * B ^ 4 / m ^ 6 * normSq (w - v) * (B * (2 * B)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (hB x hx) (hY hw x hx) h3.le hB0.le) ?_
          have := normSq_nonneg (w - v)
          positivity
      _ = _ := by ring
  · have h2 := (hR z hz).hasDerivAt x hx
    refine ((((hR w hw0).hasDerivAt x hx).sub h2).div_const (w - z)).sub
      ((((hR v hv0).hasDerivAt x hx).sub h2).div_const (v - z)) |>.congr_deriv ?_
    field_simp
    ring
  · have h2 := (hR z hz).im_pos x hx
    have h3 := (hR w hw0).im_pos x hx
    have h4 := (hR v hv0).im_pos x hx
    have hMx := hM0 x hx
    have hkx := hk0 x hx
    have h5 : normSq (R w x - R v x) ≤ normSq (w - v) * (16 * B ^ 2 / m ^ 2) := by
      refine ((hR w hw0).normSq_sub_le (hR v hv0) hℓ hM0 hw0 hv0 (c := m ^ 2 / 4) hx
        (by positivity) (by nlinarith) (hY hw x hx) (hY hv x hx)).trans_eq ?_
      field_simp
      ring
    have h8 : normSq ((R v x - R z x) / (v - z)) ≤ 4 * B ^ 2 / m ^ 2 := by
      rw [normSq_div, div_le_iff₀ (normSq_pos.2 hvz')]
      refine ((hR v hv0).normSq_sub_le (hR z hz) hℓ hM0 hv0 hz (c := m ^ 2 / 2) hx
        (by positivity) (by rw [← hm]; nlinarith) (hY hv x hx) (hB x hx)).trans_eq ?_
      field_simp
      ring
    have hmw : m ^ 2 / 2 ≤ m * w.im := by nlinarith
    have hn := normSq_nonneg (w - v)
    have h9 : k x * k x ≤ K * M x * (K * M x) :=
      mul_le_mul (hK x hx) (hK x hx) hkx.le (by positivity)
    rw [normSq_neg, normSq_mul, normSq_mul, normSq_ofReal]
    calc k x * k x * normSq (R w x - R v x) * normSq ((R v x - R z x) / (v - z))
        ≤ K * M x * (K * M x) * (normSq (w - v) * (16 * B ^ 2 / m ^ 2)) * (4 * B ^ 2 / m ^ 2) :=
          mul_le_mul (mul_le_mul h9 h5 (normSq_nonneg _) (by positivity)) h8 (normSq_nonneg _)
            (by positivity)
      _ = 128 * K ^ 2 * B ^ 4 / m ^ 6 * normSq (w - v) * (m ^ 2 / 2) * M x ^ 2 := by
          field_simp
          ring
      _ ≤ 128 * K ^ 2 * B ^ 4 / m ^ 6 * normSq (w - v) * (m * w.im) * M x ^ 2 := by
          gcongr

/-- **The integral of the closed solution is a holomorphic function of the exponent.** -/
theorem differentiableOn_integral_closedRiccati
    (hR : ∀ z : ℂ, 0 < z.im → IsClosedRiccati ℓ k M z (R z)) (hℓ : 0 < ℓ)
    (hk : Continuous k) (hM : Continuous M) (hk0 : ∀ x ∈ Icc 0 ℓ, 0 < k x)
    (hM0 : ∀ x ∈ Icc 0 ℓ, 0 < M x) :
    DifferentiableOn ℂ (fun z => ∫ x in 0..ℓ, (k x : ℂ) * R z x) {z | 0 < z.im} := by
  intro z (hz : 0 < z.im)
  obtain ⟨L, hL0, hL⟩ := exists_normSq_slope_sub_le hR hℓ hk hM hk0 hM0 hz
  obtain ⟨K, hK0, hK⟩ := exists_le_mul (ℓ := ℓ) hk.continuousOn continuousOn_const
    fun _ _ => one_pos
  simp only [mul_one] at hK
  set F : ℂ → ℂ := fun z => ∫ x in 0..ℓ, (k x : ℂ) * R z x with hF
  set s : Set ℂ := {w | w ≠ z ∧ ‖w - z‖ ≤ z.im / 2} with hs
  have hint : ∀ {w : ℂ}, 0 < w.im →
      IntervalIntegrable (fun x => (k x : ℂ) * R w x) MeasureTheory.volume 0 ℓ := fun hw =>
    (ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hℓ.le]
      exact (continuous_ofReal.comp hk).continuousOn.mul (hR _ hw).continuousOn))
  have hslope : ∀ w ∈ s, slope F z w
      = ∫ x in 0..ℓ, (k x : ℂ) * ((R w x - R z x) / (w - z)) := fun w hw => by
    have hw0 : 0 < w.im := by linarith [half_le_im hw.2]
    rw [slope_def_field, hF, ← intervalIntegral.integral_sub (hint hw0) (hint hz),
      ← intervalIntegral.integral_div]
    exact intervalIntegral.integral_congr fun x _ => by ring
  have hlip : LipschitzOnWith (Real.toNNReal (K * √L * ℓ)) (slope F z) s := by
    refine LipschitzOnWith.of_dist_le_mul fun w hw v hv => ?_
    have hw0 : 0 < w.im := by linarith [half_le_im hw.2]
    have hv0 : 0 < v.im := by linarith [half_le_im hv.2]
    have hc : ∀ {w : ℂ}, 0 < w.im → IntervalIntegrable
        (fun x => (k x : ℂ) * ((R w x - R z x) / (w - z))) MeasureTheory.volume 0 ℓ := fun {w} hw =>
      (((hint hw).sub (hint hz)).div_const (w - z)).congr fun x _ => by ring
    rw [dist_eq_norm, dist_eq_norm, hslope w hw, hslope v hv,
      ← intervalIntegral.integral_sub (hc hw0) (hc hv0), Real.coe_toNNReal _ (by positivity)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := K * (√L * ‖w - v‖)) fun x hx => ?_).trans_eq ?_
    · rw [uIoc_of_le hℓ.le] at hx
      have hx' := Ioc_subset_Icc_self hx
      rw [← mul_sub, norm_mul, norm_real, Real.norm_of_nonneg (hk0 x hx').le]
      refine mul_le_mul (hK x hx') ?_ (norm_nonneg _) hK0.le
      have h1 := Real.sqrt_le_sqrt (hL w v hw.1 hv.1 hw.2 hv.2 x hx')
      rwa [Real.sqrt_mul hL0, normSq_eq_norm_sq, normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_sq (norm_nonneg _)] at h1
    · rw [sub_zero, abs_of_pos hℓ]
      ring
  have hmem : s ∈ 𝓝[≠] z := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (Metric.closedBall_mem_nhds z (half_pos hz))] with w h1 h2
    exact ⟨h1, by rwa [← dist_eq_norm]⟩
  obtain ⟨d, hd⟩ := CompleteSpace.complete ((cauchy_nhds.mono' inferInstance
    nhdsWithin_le_nhds).map_of_le hlip.uniformContinuousOn (le_principal_iff.2 hmem))
  exact (hasDerivAt_iff_tendsto_slope.2 hd).differentiableAt.differentiableWithinAt

end Holomorphic

namespace IsClosedRiccati

variable (h : IsClosedRiccati ℓ k M z r)
include h

private theorem continuousOn_mul (hk : Continuous k) :
    ContinuousOn (fun x => (k x : ℂ) * r x) (Icc 0 ℓ) :=
  (continuous_ofReal.comp hk).continuousOn.mul h.continuousOn

/-- The mean of the imaginary part is positive. -/
theorem integral_im_pos (hℓ : 0 < ℓ) (hk : Continuous k) (hk0 : ∀ x ∈ Icc 0 ℓ, 0 < k x) :
    0 < (∫ x in 0..ℓ, (k x : ℂ) * r x).im := by
  have hc := h.continuousOn_mul hk
  have h1 := imCLM.intervalIntegral_comp_comm (μ := MeasureTheory.volume) (a := 0) (b := ℓ)
    (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hℓ.le]))
  simp only [imCLM_apply, im_ofReal_mul] at h1
  rw [← h1]
  refine intervalIntegral.integral_pos hℓ (hk.continuousOn.mul
    (continuous_im.comp_continuousOn h.continuousOn)) (fun x hx => ?_)
    ⟨0, left_mem_Icc.2 hℓ.le, mul_pos (hk0 0 (left_mem_Icc.2 hℓ.le))
      (h.im_pos 0 (left_mem_Icc.2 hℓ.le))⟩
  have hx' := Ioc_subset_Icc_self hx
  exact (mul_pos (hk0 x hx') (h.im_pos x hx')).le

/-- **The mean of `1 + 2 Re r` is positive**: it is the mean of `Im z M / Im r`. -/
theorem integral_re_pos (hℓ : 0 < ℓ) (hk : Continuous k) (hM : Continuous M)
    (hM0 : ∀ x ∈ Icc 0 ℓ, 0 < M x) (hz : 0 < z.im) :
    0 < (∫ x in 0..ℓ, k x) + 2 * (∫ x in 0..ℓ, (k x : ℂ) * r x).re := by
  have hr := h.continuousOn
  have hc := h.continuousOn_mul hk
  have hu : uIcc 0 ℓ = Icc 0 ℓ := uIcc_of_le hℓ.le
  have h1 := reCLM.intervalIntegral_comp_comm (μ := MeasureTheory.volume) (a := 0) (b := ℓ)
    (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hℓ.le]))
  simp only [reCLM_apply, re_ofReal_mul] at h1
  have hq : ContinuousOn (fun x => z.im * M x / (r x).im) (Icc 0 ℓ) :=
    (continuous_const.mul hM).continuousOn.div (continuous_im.comp_continuousOn hr)
      fun x hx => (h.im_pos x hx).ne'
  have hkr : ContinuousOn (fun x => k x * (r x).re) (Icc 0 ℓ) :=
    hk.continuousOn.mul (continuous_re.comp_continuousOn hr)
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := ℓ)
    (f := fun x => Real.log (r x).im)
    (f' := fun x => z.im * M x / (r x).im - (k x + 2 * (k x * (r x).re))) (fun x hx => by
      rw [hu] at hx
      have h3 := h.im_pos x hx
      refine ((h.hasDerivAt_im hx).log h3.ne').congr_deriv ?_
      field_simp) (ContinuousOn.intervalIntegrable (by
        rw [hu]
        exact hq.sub (hk.continuousOn.add (continuousOn_const.mul hkr))))
  rw [h.closed, sub_self, intervalIntegral.integral_sub
    (ContinuousOn.intervalIntegrable (by rwa [hu]))
    (ContinuousOn.intervalIntegrable (by
      rw [hu]
      exact hk.continuousOn.add (continuousOn_const.mul hkr))),
    intervalIntegral.integral_add (hk.intervalIntegrable _ _)
    (ContinuousOn.intervalIntegrable (by
      rw [hu]
      exact continuousOn_const.mul hkr)), intervalIntegral.integral_const_mul, h1,
    sub_eq_zero] at h2
  rw [← h2]
  have hpos : ∀ x ∈ Icc 0 ℓ, 0 < z.im * M x / (r x).im := fun x hx =>
    div_pos (mul_pos hz (hM0 x hx)) (h.im_pos x hx)
  exact intervalIntegral.integral_pos hℓ hq (fun x hx => (hpos x (Ioc_subset_Icc_self hx)).le)
    ⟨0, left_mem_Icc.2 hℓ.le, hpos 0 (left_mem_Icc.2 hℓ.le)⟩

/-- The integral of the equation: `∫ k r = z ∫ M - ∫ k r²`. -/
theorem integral_eq (hℓ : 0 < ℓ) (hk : Continuous k) (hM : Continuous M) :
    ∫ x in 0..ℓ, (k x : ℂ) * r x
      = z * (∫ x in 0..ℓ, M x : ℝ) - ∫ x in 0..ℓ, (k x : ℂ) * r x ^ 2 := by
  have hu : uIcc 0 ℓ = Icc 0 ℓ := uIcc_of_le hℓ.le
  have h1 := h.continuousOn_mul hk
  have h2 : ContinuousOn (fun x => (k x : ℂ) * r x ^ 2) (Icc 0 ℓ) :=
    (continuous_ofReal.comp hk).continuousOn.mul (h.continuousOn.pow 2)
  have h3 : Continuous fun x => z * (M x : ℂ) := continuous_const.mul (continuous_ofReal.comp hM)
  have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := ℓ) (f := r)
    (f' := fun x => z * M x - (k x * r x + k x * r x ^ 2)) (fun x hx => by
      rw [hu] at hx
      exact (h.hasDerivAt x hx).congr_deriv (by ring)) (ContinuousOn.intervalIntegrable (by
        rw [hu]
        exact h3.continuousOn.sub (h1.add h2)))
  rw [h.closed, sub_self, intervalIntegral.integral_sub (h3.intervalIntegrable _ _)
    (ContinuousOn.intervalIntegrable (by rw [hu]; exact h1.add h2)),
    intervalIntegral.integral_add (ContinuousOn.intervalIntegrable (by rwa [hu]))
    (ContinuousOn.intervalIntegrable (by rwa [hu])), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal] at h4
  linear_combination -h4

/-- On the imaginary axis the solution is of the order of the exponent. -/
private theorem norm_le {ε c : ℝ} (hz : z = ε * I) (hε : 0 < ε) (hℓ : 0 < ℓ)
    (hM : ∀ x ∈ Icc 0 ℓ, 0 < M x) (hk : ∀ x ∈ Icc 0 ℓ, 0 < k x) (hc0 : 0 < c)
    (hc : ∀ x ∈ Icc 0 ℓ, M x ≤ c * k x) {x : ℝ} (hx : x ∈ Icc 0 ℓ) : ‖r x‖ ≤ c * ε := by
  have h0 : z.im = ε := by simp [hz]
  have h1 := h.normSq_mul_im_le hℓ hM hk (by rwa [h0]) hc hx
  have h2 : normSq z = ε ^ 2 := by simp [hz, pow_two]
  have h3 := h.im_pos x hx
  have h4 : 0 < ‖r x‖ := h3.trans_le ((le_abs_self _).trans (abs_im_le_norm _))
  rw [h0, h2, normSq_eq_norm_sq] at h1
  have h5 : ‖r x‖ * (‖r x‖ * ε) ≤ c * ε * (‖r x‖ * ε) :=
    calc ‖r x‖ * (‖r x‖ * ε) = ‖r x‖ ^ 2 * ε := by ring
      _ ≤ c * ε ^ 2 * (r x).im := h1
      _ ≤ c * ε ^ 2 * ‖r x‖ := mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (abs_im_le_norm _)) (by positivity)
      _ = _ := by ring
  exact le_of_mul_le_mul_right h5 (by positivity)

end IsClosedRiccati

/-- The integral of `k f` is bounded by `∫ k` times a bound of `f`. -/
private theorem norm_integral_ofReal_mul_le {f : ℝ → ℂ} {C : ℝ} (hℓ : 0 < ℓ) (hk : Continuous k)
    (hk0 : ∀ x ∈ Icc 0 ℓ, 0 < k x) (hf : ∀ x ∈ Icc 0 ℓ, ‖f x‖ ≤ C) :
    ‖∫ x in 0..ℓ, (k x : ℂ) * f x‖ ≤ (∫ x in 0..ℓ, k x) * C := by
  rw [← intervalIntegral.integral_mul_const]
  refine intervalIntegral.norm_integral_le_of_norm_le hℓ.le (.of_forall fun x hx => ?_)
    ((hk.mul continuous_const).intervalIntegrable _ _)
  have hx' := Ioc_subset_Icc_self hx
  rw [norm_mul, norm_real, Real.norm_of_nonneg (hk0 x hx').le]
  exact mul_le_mul_of_nonneg_left (hf x hx') (hk0 x hx').le

/-- **The boundary point `0`**: on the imaginary axis `∫ k r` tends to `0`, and its imaginary part
divided by the exponent tends to `∫ M`. -/
private theorem tendsto_integral_closedRiccati {R : ℂ → ℝ → ℂ}
    (hR : ∀ z : ℂ, 0 < z.im → IsClosedRiccati ℓ k M z (R z)) (hℓ : 0 < ℓ) (hk : Continuous k)
    (hM : Continuous M) (hk0 : ∀ x ∈ Icc 0 ℓ, 0 < k x) (hM0 : ∀ x ∈ Icc 0 ℓ, 0 < M x) :
    Tendsto (fun ε : ℝ => ∫ x in 0..ℓ, (k x : ℂ) * R (ε * I) x) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun ε : ℝ => (∫ x in 0..ℓ, (k x : ℂ) * R (ε * I) x).im / ε) (𝓝[>] 0)
        (𝓝 (∫ x in 0..ℓ, M x)) := by
  obtain ⟨c, hc0, hc⟩ := exists_le_mul hM.continuousOn hk.continuousOn hk0
  have hε : ∀ {ε : ℝ}, 0 < ε → 0 < ((ε : ℂ) * I).im := fun h => by simpa using h
  have hn : ∀ {ε : ℝ}, 0 < ε → ∀ x ∈ Icc 0 ℓ, ‖R (ε * I) x‖ ≤ c * ε := fun h x hx =>
    (hR _ (hε h)).norm_le rfl h hℓ hM0 hk0 hc0 hc hx
  set A := ∫ x in 0..ℓ, k x with hA
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  constructor
  · refine squeeze_zero_norm' (a := fun ε => A * (c * ε)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε h
      exact norm_integral_ofReal_mul_le hℓ hk hk0 (hn h)
    · simpa using (hid.const_mul c).const_mul A
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      (g := fun ε => A * (c ^ 2 * ε)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (h : 0 < ε)
      have h2 := norm_integral_ofReal_mul_le hℓ hk hk0 (f := fun x => R (ε * I) x ^ 2)
        (C := (c * ε) ^ 2) fun x hx => by
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hn h x hx) 2
      have h3 : (∫ x in 0..ℓ, (k x : ℂ) * R (ε * I) x).im / ε - ∫ x in 0..ℓ, M x
          = -(∫ x in 0..ℓ, (k x : ℂ) * R (ε * I) x ^ 2).im / ε := by
        rw [(hR _ (hε h)).integral_eq hℓ hk hM, sub_im, im_mul_ofReal, im_ofReal_mul, I_im]
        field_simp
        ring
      rw [h3, norm_div, norm_neg, Real.norm_of_nonneg h.le, div_le_iff₀ h]
      exact (abs_im_le_norm _).trans (h2.trans_eq (by rw [← hA]; ring))
    · simpa using (hid.const_mul (c ^ 2)).const_mul A

/-- The imaginary part of `(1/2 + F/A)²` for real `A`. -/
private theorem im_sq_half_add (F : ℂ) {A : ℝ} (hA : A ≠ 0) :
    ((1 / 2 + F / A) ^ 2).im = (A + 2 * F.re) * F.im / A ^ 2 := by
  have e1 : (1 / 2 + F / A).re = 1 / 2 + F.re / A := by
    rw [add_re, div_ofReal_re]
    norm_num
  have e2 : (1 / 2 + F / A).im = F.im / A := by
    rw [add_im, div_ofReal_im]
    norm_num
  rw [pow_two, mul_im, e1, e2]
  field_simp
  ring

/-- **The map of the mean solution.** There is a holomorphic map `H` of the upper half-plane into
itself with `H z = (1/2 + ∫ k r / ∫ k)²` for the closed solution `r` with the exponent `z`; at the
boundary point `0` it has the value `1/4` and the slope `∫ M / ∫ k`. -/
theorem exists_floquetMap (hℓ : 0 < ℓ) (hk : Continuous k) (hM : Continuous M)
    (hk0 : ∀ x ∈ Icc 0 ℓ, 0 < k x) (hM0 : ∀ x ∈ Icc 0 ℓ, 0 < M x) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H {z | 0 < z.im} ∧ (∀ z : ℂ, 0 < z.im → 0 < (H z).im)
      ∧ (∀ (z : ℂ) (r : ℝ → ℂ), 0 < z.im → IsClosedRiccati ℓ k M z r →
        H z = (1 / 2 + (∫ x in 0..ℓ, (k x : ℂ) * r x) / (∫ x in 0..ℓ, k x : ℝ)) ^ 2)
      ∧ Tendsto (fun ε : ℝ => H (ε * I)) (𝓝[>] 0) (𝓝 (1 / 4))
      ∧ Tendsto (fun ε : ℝ => (H (ε * I)).im / ε) (𝓝[>] 0)
        (𝓝 ((∫ x in 0..ℓ, M x) / ∫ x in 0..ℓ, k x)) := by
  have hex : ∀ z : ℂ, ∃ r, 0 < z.im → IsClosedRiccati ℓ k M z r := fun z => by
    by_cases hz : 0 < z.im
    · obtain ⟨r, hr⟩ := exists_isClosedRiccati hℓ hk hM hk0 hM0 hz
      exact ⟨r, fun _ => hr⟩
    · exact ⟨fun _ => 0, fun h => absurd h hz⟩
  choose R hR using hex
  have hl : (0 : ℝ) ∈ Icc 0 ℓ := left_mem_Icc.2 hℓ.le
  set A := ∫ x in 0..ℓ, k x with hA
  have hA0 : 0 < A := intervalIntegral.integral_pos hℓ hk.continuousOn
    (fun x hx => (hk0 x (Ioc_subset_Icc_self hx)).le) ⟨0, hl, hk0 0 hl⟩
  have hA1 : (A : ℂ) ≠ 0 := ofReal_ne_zero.2 hA0.ne'
  set F : ℂ → ℂ := fun z => ∫ x in 0..ℓ, (k x : ℂ) * R z x with hF
  obtain ⟨hF0, hF1⟩ := tendsto_integral_closedRiccati hR hℓ hk hM hk0 hM0
  change Tendsto (fun ε : ℝ => F (ε * I)) (𝓝[>] 0) (𝓝 0) at hF0
  change Tendsto (fun ε : ℝ => (F (ε * I)).im / ε) (𝓝[>] 0) (𝓝 (∫ x in 0..ℓ, M x)) at hF1
  refine ⟨fun z => (1 / 2 + F z / A) ^ 2, ?_, fun z hz => ?_, fun z r hz hr => ?_, ?_, ?_⟩
  · exact (((differentiableOn_integral_closedRiccati hR hℓ hk hM hk0 hM0).div_const _).const_add
      _).pow 2
  · rw [im_sq_half_add _ hA0.ne']
    exact div_pos (mul_pos ((hR z hz).integral_re_pos hℓ hk hM hM0 hz)
      ((hR z hz).integral_im_pos hℓ hk hk0)) (by positivity)
  · have h1 : F z = ∫ x in 0..ℓ, (k x : ℂ) * r x := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hℓ.le] at hx
      simp only [(hR z hz).unique hr hℓ hM0 hz hx]
    simp only [h1]
  · have h1 := ((hF0.div_const (A : ℂ)).const_add (1 / 2)).pow 2
    convert h1 using 2
    norm_num
  · simp only [im_sq_half_add _ hA0.ne']
    have h1 := (((continuous_re.tendsto _).comp hF0).const_mul 2).const_add A
    have h2 := (h1.mul hF1).div_const (A ^ 2)
    have e : (A + 2 * (0 : ℂ).re) * (∫ x in 0..ℓ, M x) / A ^ 2 = (∫ x in 0..ℓ, M x) / A := by
      rw [zero_re, mul_zero, add_zero]
      field_simp
    rw [e] at h2
    refine h2.congr fun ε => ?_
    simp only [Function.comp_apply]
    ring

end PhysicsMath.Mathematics
