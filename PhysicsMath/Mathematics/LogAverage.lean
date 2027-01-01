module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PhysicsMath.Mathematics.HalfLineODE

/-!
# Integrals of functions that decay like `1/t`

If `t f(t) → c`, the integral `∫₀ᵗ f` grows like `c log t`, and the integral of that grows like
`c t log t`. Pure analysis; no physical assumption is used.

## Main results
- `tendsto_integral_div_log`: `(∫₀ᵗ f) / log t → c`
- `tendsto_integral_div_mul_log`: `(∫₀ᵗ I) / (t log t) → c` if `I` is nondecreasing and
  `I / log t → c`
- `integral_sub_mul_eq_integral_integral`: `∫₀ᵗ (t - s) f(s) ds = ∫₀ᵗ ∫₀ˢ f`
- `integral_integral_abs_sub`: `∫₀ᵗ ∫₀ᵗ f(|s - r|) dr ds = 2 ∫₀ᵗ (t - s) f(s) ds`
-/

@[expose] public section

open Real MeasureTheory Filter Set intervalIntegral
open scoped Topology Interval

namespace PhysicsMath.Mathematics

variable {f I : ℝ → ℝ} {c t : ℝ}

/-- **A function with `t f(t) → c` has an integral that grows like `c log t`.** -/
theorem tendsto_integral_div_log (hf : ContinuousOn f (Ici 0))
    (h : Tendsto (fun t => t * f t) atTop (𝓝 c)) :
    Tendsto (fun t => (∫ s in 0..t, f s) / log t) atTop (𝓝 c) := by
  set F := fun t => ∫ s in 0..t, f s with hF
  have hd : ∀ x, 1 ≤ x → HasDerivWithinAt F (f x) (Ici 1) x := by
    intro x hx
    have hx0 : 0 < x := one_pos.trans_le hx
    have hint : IntervalIntegrable f volume 0 x :=
      (hf.mono (by rw [uIcc_of_le hx0.le]; exact Icc_subset_Ici_self)).intervalIntegrable
    have hev : ContinuousOn f (Ioi 0) := hf.mono Ioi_subset_Ici_self
    exact (integral_hasDerivAt_right hint
      (hev.stronglyMeasurableAtFilter isOpen_Ioi x hx0)
      (hev.continuousAt (Ioi_mem_nhds hx0))).hasDerivWithinAt
  -- in the variable `l = log t` the function grows linearly
  have hG : Tendsto (fun l => F (exp l) / l) atTop (𝓝 c) := by
    refine tendsto_div_self_of_tendsto_deriv (f' := fun l => exp l * f (exp l)) (fun l hl => ?_)
      (h.comp tendsto_exp_atTop)
    have hmaps : MapsTo exp (Ici 0) (Ici 1) := fun x hx => one_le_exp hx
    refine ((hd _ (hmaps hl)).comp l (hasDerivAt_exp l).hasDerivWithinAt hmaps).congr_deriv ?_
    rw [mul_comm]
  refine (hG.comp tendsto_log_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Function.comp_apply, exp_log ht]

/-- **The integral of a nondecreasing function that grows like `c log t` grows like
`c t log t`.** -/
theorem tendsto_integral_div_mul_log (hI : MonotoneOn I (Ici 0)) (h0 : ∀ t, 0 ≤ t → 0 ≤ I t)
    (h : Tendsto (fun t => I t / log t) atTop (𝓝 c)) :
    Tendsto (fun t => (∫ s in 0..t, I s) / (t * log t)) atTop (𝓝 c) := by
  have hint : ∀ a b, 0 ≤ a → 0 ≤ b → IntervalIntegrable I volume a b := fun a b ha hb =>
    (hI.mono (show uIcc a b ⊆ Ici 0 from fun x hx => (le_min ha hb).trans hx.1)).intervalIntegrable
  have hc : 0 ≤ c := by
    refine ge_of_tendsto h ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    exact div_nonneg (h0 t (zero_le_one.trans ht)) (log_nonneg ht)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · -- from below: the part `[δt, t]` alone
    obtain ⟨δ, hδ0, hδ1, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ a < (1 - δ) * c := by
      have hlim : Tendsto (fun δ : ℝ => (1 - δ) * c) (𝓝[>] 0) (𝓝 c) := by
        have : Tendsto (fun δ : ℝ => (1 - δ) * c) (𝓝 0) (𝓝 ((1 - 0) * c)) :=
          (tendsto_const_nhds.sub tendsto_id).mul_const c
        rw [sub_zero, one_mul] at this
        exact tendsto_nhdsWithin_of_tendsto_nhds this
      obtain ⟨δ, h1, h2⟩ := ((hlim.eventually (lt_mem_nhds ha)).and
        (Ioo_mem_nhdsGT one_pos)).exists
      exact ⟨δ, h2.1, h2.2, h1⟩
    have hlow : Tendsto (fun t => (1 - δ) * (I (δ * t) / log (δ * t) * (log (δ * t) / log t)))
        atTop (𝓝 ((1 - δ) * (c * 1))) := by
      have hδt : Tendsto (fun t => δ * t) atTop atTop := tendsto_id.const_mul_atTop hδ0
      refine ((h.comp hδt).mul ?_).const_mul _
      have : Tendsto (fun t => log δ / log t + 1) atTop (𝓝 (0 + 1)) :=
        (tendsto_const_nhds.div_atTop tendsto_log_atTop).add_const 1
      rw [zero_add] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 1] with t ht
      have hl := (log_pos ht).ne'
      rw [log_mul hδ0.ne' (zero_lt_one.trans ht).ne', add_div, div_self hl]
    rw [mul_one] at hlow
    filter_upwards [hlow.eventually (lt_mem_nhds hδ), eventually_gt_atTop 1,
      eventually_gt_atTop δ⁻¹] with t ht ht1 ht2
    have ht0 : 0 < t := one_pos.trans ht1
    have hδt : 1 < δ * t := by
      have := mul_lt_mul_of_pos_left ht2 hδ0
      rwa [mul_inv_cancel₀ hδ0.ne'] at this
    have hδt0 : 0 ≤ δ * t := (zero_lt_one.trans hδt).le
    have hδle : δ * t ≤ t := mul_le_of_le_one_left ht0.le hδ1.le
    have hbound : (t - δ * t) * I (δ * t) ≤ ∫ s in 0..t, I s := by
      have h1 : ∫ _ in δ * t..t, I (δ * t) ≤ ∫ s in δ * t..t, I s :=
        integral_mono_on hδle intervalIntegrable_const (hint _ _ hδt0 ht0.le)
          fun x hx => hI hδt0 (hδt0.trans hx.1) hx.1
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      have h2 : 0 ≤ ∫ s in 0..δ * t, I s :=
        integral_nonneg hδt0 fun x hx => h0 x hx.1
      have h3 := integral_add_adjacent_intervals (hint 0 (δ * t) le_rfl hδt0)
        (hint (δ * t) t hδt0 ht0.le)
      linarith
    refine ht.trans_le ?_
    have htl : 0 < t * log t := mul_pos ht0 (log_pos ht1)
    rw [div_mul_div_cancel₀ (log_pos hδt).ne', le_div_iff₀ htl]
    refine le_of_eq_of_le ?_ hbound
    have := (log_pos ht1).ne'
    field_simp
  · filter_upwards [h.eventually (gt_mem_nhds ha), eventually_gt_atTop 1] with t ht ht1
    have ht0 : 0 < t := one_pos.trans ht1
    have hbound : ∫ s in 0..t, I s ≤ t * I t := by
      have h1 : ∫ s in 0..t, I s ≤ ∫ _ in 0..t, I t :=
        integral_mono_on ht0.le (hint _ _ le_rfl ht0.le) intervalIntegrable_const
          fun x hx => hI hx.1 ht0.le hx.2
      rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    refine lt_of_le_of_lt ?_ ht
    rw [div_le_iff₀ (mul_pos ht0 (log_pos ht1))]
    refine hbound.trans_eq ?_
    have := (log_pos ht1).ne'
    field_simp

/-- `∫₀ᵗ (t - s) f(s) ds` is the twice iterated integral of `f`. -/
theorem integral_sub_mul_eq_integral_integral (hf : ContinuousOn f (Ici 0)) (ht : 0 ≤ t) :
    ∫ s in 0..t, (t - s) * f s = ∫ s in 0..t, ∫ r in 0..s, f r := by
  have hsub : uIcc 0 t ⊆ Ici 0 := by
    rw [uIcc_of_le ht]
    exact Icc_subset_Ici_self
  have hfi : IntervalIntegrable f volume 0 t := (hf.mono hsub).intervalIntegrable
  have h := integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right (a := 0) (b := t)
    (u := fun s => t - s) (v := fun s => ∫ r in 0..s, f r) (u' := fun _ => -1) (v' := f)
    (by fun_prop) (continuousOn_primitive_interval' hfi left_mem_uIcc)
    (fun x _ => ((hasDerivAt_id x).const_sub t).hasDerivWithinAt)
    (fun x hx => ?_) intervalIntegrable_const hfi
  · rw [h]
    simp
  · rw [min_eq_left ht, max_eq_right ht] at hx
    have hev : ContinuousOn f (Ioi 0) := hf.mono Ioi_subset_Ici_self
    have hxi : IntervalIntegrable f volume 0 x :=
      (hf.mono (by rw [uIcc_of_le hx.1.le]; exact Icc_subset_Ici_self)).intervalIntegrable
    exact (integral_hasDerivAt_right hxi (hev.stronglyMeasurableAtFilter isOpen_Ioi x hx.1)
      (hev.continuousAt (Ioi_mem_nhds hx.1))).hasDerivWithinAt

/-- The integral of `f(|s - r|)` over the square `[0, t]²`. -/
theorem integral_integral_abs_sub (hf : ContinuousOn f (Ici 0)) (ht : 0 ≤ t) :
    ∫ s in 0..t, ∫ r in 0..t, f |s - r| = 2 * ∫ s in 0..t, (t - s) * f s := by
  set F := fun s => ∫ r in 0..s, f r with hF
  have hg : Continuous fun x => f |x| :=
    hf.comp_continuous continuous_abs fun x => abs_nonneg x
  have habs : ∀ s, 0 ≤ s → ∫ r in 0..s, f |r| = F s := fun s hs =>
    integral_congr fun r hr => by
      rw [uIcc_of_le hs] at hr
      simp only [abs_of_nonneg hr.1]
  have hinner : ∀ s ∈ uIcc 0 t, ∫ r in 0..t, f |s - r| = F s + F (t - s) := by
    intro s hs
    rw [uIcc_of_le ht] at hs
    have hi : ∀ a b, IntervalIntegrable (fun r => f |s - r|) volume a b := fun a b =>
      (hg.comp (continuous_const.sub continuous_id)).intervalIntegrable a b
    rw [← integral_add_adjacent_intervals (hi 0 s) (hi s t)]
    congr 1
    · rw [integral_comp_sub_left (fun x => f |x|) s, sub_self, sub_zero, habs s hs.1]
    · rw [← habs (t - s) (sub_nonneg.2 hs.2)]
      simp_rw [abs_sub_comm s]
      rw [integral_comp_sub_right (fun x => f |x|) s, sub_self]
  have hFc : ContinuousOn F (uIcc 0 t) :=
    continuousOn_primitive_interval' (hf.mono (by
      rw [uIcc_of_le ht]
      exact Icc_subset_Ici_self)).intervalIntegrable left_mem_uIcc
  have hFr : ContinuousOn (fun s => F (t - s)) (uIcc 0 t) :=
    hFc.comp (by fun_prop) fun s hs => by
      rw [uIcc_of_le ht] at hs ⊢
      exact ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩
  rw [integral_congr hinner, intervalIntegral.integral_add hFc.intervalIntegrable
    hFr.intervalIntegrable, integral_comp_sub_left F t, sub_self, sub_zero,
    integral_sub_mul_eq_integral_integral hf ht, two_mul]

end PhysicsMath.Mathematics
