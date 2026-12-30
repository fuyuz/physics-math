module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Functions on a half line

Pure analysis; no physical assumption is used.

## Main results
- `eq_of_hasDerivAt_zero_Ioi`: a continuous function on `[0, ∞)` with derivative zero inside is
  constant
- `exists_ge_lt_of_integrableOn`: an integrable function gets small arbitrarily far out
- `tendsto_zero_of_integrableOn_of_sqrt`: a nonnegative integrable function that is Hölder
  continuous of exponent `1/2` tends to zero
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology

namespace PhysicsMath.Mathematics

/-- A function that is continuous on `[0, ∞)` with derivative zero for `t > 0` is constant. -/
theorem eq_of_hasDerivAt_zero_Ioi {f : ℝ → ℝ} (hc : ContinuousOn f (Ici 0))
    (hd : ∀ t, 0 < t → HasDerivAt f 0 t) {t : ℝ} (ht : 0 ≤ t) : f t = f 0 := by
  have h : EqOn f (fun _ => f 1) (Ioi 0) := fun x hx =>
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hd y hy).deriv) hx (mem_Ioi.2 one_pos)
  have h' : EqOn f (fun _ => f 1) (Ici 0) :=
    h.of_subset_closure hc continuousOn_const Ioi_subset_Ici_self (closure_Ioi 0).ge
  rw [h' (mem_Ici.2 ht), h' self_mem_Ici]

/-- An integrable function on `(0, ∞)` is below every `ε > 0` somewhere beyond every point. -/
theorem exists_ge_lt_of_integrableOn {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) {ε : ℝ}
    (hε : 0 < ε) (a : ℝ) : ∃ t, a ≤ t ∧ 0 < t ∧ f t < ε := by
  by_contra h
  push Not at h
  set b := max a 1 with hb
  have hb0 : 0 < b := lt_of_lt_of_le one_pos (le_max_right _ _)
  have h1 : IntegrableOn (fun _ : ℝ => ε) (Ioi b) := by
    refine (hf.mono_set (Ioi_subset_Ioi hb0.le)).mono' aestronglyMeasurable_const
      ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : b < t) => ?_)
    rw [Real.norm_of_nonneg hε.le]
    exact h t ((le_max_left _ _).trans ht.le) (hb0.trans ht)
  rcases (integrableOn_const_iff (C := ε) (by simp)).1 h1 with h2 | h2
  · rw [eNorm_eq_zero] at h2
    exact hε.ne' h2
  · simp at h2

/-- A nonnegative integrable function on `(0, ∞)` with `|f x - f y| ≤ C √|x - y|` tends to zero. -/
theorem tendsto_zero_of_integrableOn_of_sqrt {f : ℝ → ℝ} {C : ℝ} (hf : IntegrableOn f (Ioi 0))
    (h0 : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hC : ∀ x y, 0 ≤ x → 0 ≤ y → |f x - f y| ≤ C * √|x - y|) : Tendsto f atTop (𝓝 0) := by
  have hC0 : 0 ≤ C := by
    simpa using (abs_nonneg _).trans (hC 1 0 zero_le_one le_rfl)
  refine tendsto_order.2 ⟨fun a ha => (eventually_ge_atTop 0).mono fun t ht =>
    ha.trans_le (h0 t ht), fun ε hε => ?_⟩
  set δ := (ε / (2 * (C + 1))) ^ 2 with hδ
  have hC1 : 0 < C + 1 := by linarith
  have hδ0 : 0 < δ := pow_pos (div_pos hε (by linarith)) 2
  have hsq : C * √δ ≤ ε / 2 := by
    rw [hδ, Real.sqrt_sq (div_nonneg hε.le (by linarith))]
    have : (C + 1) * (ε / (2 * (C + 1))) = ε / 2 := by
      field_simp
    rw [← this]
    exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hε.le (by linarith))
  have htail : Tendsto (fun a => ∫ x in Ioi a, f x) atTop (𝓝 0) := by
    have h1 := intervalIntegral_tendsto_integral_Ioi 0 hf tendsto_id
    have h2 := h1.const_sub (∫ x in Ioi 0, f x)
    rw [sub_self] at h2
    refine h2.congr' ((eventually_ge_atTop 0).mono fun a ha => ?_)
    rw [id, ← intervalIntegral.integral_Ioi_sub_Ioi hf ha, sub_sub_cancel]
  filter_upwards [htail.eventually_lt_const (mul_pos hδ0 (half_pos hε)), eventually_ge_atTop 0]
    with t ht ht0
  by_contra hft
  rw [not_lt] at hft
  have hlow : ∀ x ∈ Ioc t (t + δ), ε / 2 ≤ f x := fun x hx => by
    have h1 := hC t x ht0 (ht0.trans hx.1.le)
    have h2 : |t - x| ≤ δ := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hx.1.le)]
      linarith [hx.2]
    have h3 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2) hC0
    linarith [le_abs_self (f t - f x)]
  have hsub : Ioc t (t + δ) ⊆ Ioi t := fun x hx => hx.1
  have hfi : IntegrableOn f (Ioi t) := hf.mono_set (Ioi_subset_Ioi ht0)
  have h1 : δ * (ε / 2) ≤ ∫ x in Ioc t (t + δ), f x := by
    have h2 := setIntegral_mono_on (μ := volume) (f := fun _ => ε / 2)
      (integrableOn_const (by simp)) (hfi.mono_set hsub) measurableSet_Ioc hlow
    rwa [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), add_sub_cancel_left,
      smul_eq_mul] at h2
  have h3 : ∫ x in Ioc t (t + δ), f x ≤ ∫ x in Ioi t, f x :=
    setIntegral_mono_set hfi ((ae_restrict_mem measurableSet_Ioi).mono fun x (hx : t < x) =>
      h0 x (ht0.trans hx.le)) (ae_of_all _ fun _ hx => hsub hx)
  linarith

/-- A Hölder continuous function of exponent `1/2` is continuous. -/
theorem continuous_of_abs_sub_le_sqrt {f : ℝ → ℝ} {C : ℝ}
    (h : ∀ x y, |f x - f y| ≤ C * √|x - y|) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have h0 : Tendsto (fun y => C * √|y - x|) (𝓝 x) (𝓝 0) := by
    have hc : Continuous fun y => C * √|y - x| := by fun_prop
    simpa using hc.tendsto x
  exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun y => by
      rw [Real.norm_eq_abs]
      exact h y x) h0)

end PhysicsMath.Mathematics
