module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Laplace's method

If `g` is continuous on `[a, b]`, takes its largest value only at an interior point `c`, and is
`C²` near `c` with `g''(c) < 0`, then `∫_a^b e^{g/T} ~ √(2πT/|g''(c)|) e^{g(c)/T}` as `T → 0⁺`.
Pure analysis; no physical assumption is used.

## Main results
- `isEquivalent_integral_exp_div`: Laplace's method

## References
- N. G. de Bruijn, *Asymptotic Methods in Analysis*, North-Holland (1958), Ch. 4
-/

@[expose] public section

open MeasureTheory Set Filter Asymptotics
open scoped Topology

namespace PhysicsMath.Mathematics

variable {g : ℝ → ℝ} {a b c : ℝ}

/-- At a critical point `g(x) - g(c) - g''(c) (x - c)²/2` is small compared with `(x - c)²`. -/
private theorem isLittleO_sub_sq (h2 : ContDiffAt ℝ 2 g c) (h1 : deriv g c = 0)
    (hd : deriv (deriv g) c ≠ 0) :
    (fun x => g x - g c - deriv (deriv g) c / 2 * (x - c) ^ 2) =o[𝓝 c]
      fun x => (x - c) ^ 2 := by
  set k := deriv (deriv g) c with hk
  obtain ⟨r, hr, hdiff⟩ : ∃ r > 0, ∀ x ∈ Metric.ball c r, DifferentiableAt ℝ g x := by
    have h := (h2.eventually (by simp)).mono fun x hx => hx.differentiableAt two_ne_zero
    exact Metric.eventually_nhds_iff_ball.1 h
  set f : ℝ → ℝ := fun x => g x - k / 2 * (x - c) ^ 2 with hf
  have hfd : ∀ x ∈ Metric.ball c r, HasDerivWithinAt f (deriv g x - k * (x - c))
      (Metric.ball c r) x := by
    intro x hx
    have h := (hdiff x hx).hasDerivAt.sub
      ((((hasDerivAt_id x).sub_const c).pow 2).const_mul (k / 2))
    refine (h.congr_deriv ?_).hasDerivWithinAt
    simp only [id]
    push_cast
    ring
  have hf' : (fun x => deriv g x - k * (x - c)) =o[𝓝[Metric.ball c r] c]
      fun x => (x - c) ^ 1 := by
    have h := (hasDerivAt_iff_isLittleO.1 (differentiableAt_of_deriv_ne_zero hd).hasDerivAt)
    rw [← hk, h1] at h
    simp only [sub_zero, smul_eq_mul] at h
    simp only [pow_one, mul_comm k]
    exact h.mono nhdsWithin_le_nhds
  have h := (convex_ball c r).isLittleO_pow_succ_real (Metric.mem_ball_self hr) hfd hf'
  rw [Metric.isOpen_ball.nhdsWithin_eq (Metric.mem_ball_self hr)] at h
  refine h.congr_left fun x => ?_
  simp only [hf, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    sub_zero]
  ring

/-- A unique nondegenerate maximum lies under a parabola on the whole interval. -/
private theorem exists_le_neg_mul_sq (hg : ContinuousOn g (Icc a b)) (hc : c ∈ Ioo a b)
    (hmax : ∀ x ∈ Icc a b, x ≠ c → g x < g c) (hd : deriv (deriv g) c < 0)
    (ho : (fun x => g x - g c - deriv (deriv g) c / 2 * (x - c) ^ 2) =o[𝓝 c]
      fun x => (x - c) ^ 2) :
    ∃ κ > 0, ∀ x ∈ Icc a b, g x - g c ≤ -κ * (x - c) ^ 2 := by
  set k := deriv (deriv g) c with hk
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff_ball.1
    (ho.def (show 0 < -k / 4 by linarith))
  have hnear' : ∀ x ∈ Metric.ball c δ, g x - g c ≤ -(-k / 4) * (x - c) ^ 2 := by
    intro x hx
    have h := (le_abs_self _).trans (hnear x hx)
    rw [Real.norm_of_nonneg (sq_nonneg _)] at h
    linear_combination h
  set S := Icc a b \ Metric.ball c δ with hS
  have hScpt : IsCompact S := isCompact_Icc.diff Metric.isOpen_ball
  rcases S.eq_empty_or_nonempty with he | hne
  · refine ⟨-k / 4, by linarith, fun x hx => hnear' x ?_⟩
    by_contra h
    exact (he ▸ ⟨hx, h⟩ : x ∈ (∅ : Set ℝ))
  obtain ⟨m, hm, hmS⟩ := hScpt.exists_isMaxOn hne (hg.mono sdiff_subset)
  have hmc : m ≠ c := fun h => hm.2 (h ▸ Metric.mem_ball_self hδ)
  have hgap : 0 < g c - g m := sub_pos.2 (hmax m hm.1 hmc)
  have hab : 0 < b - a := sub_pos.2 (hc.1.trans hc.2)
  refine ⟨min (-k / 4) ((g c - g m) / (b - a) ^ 2), lt_min (by linarith)
    (div_pos hgap (pow_pos hab 2)), fun x hx => ?_⟩
  rw [neg_mul]
  by_cases hxb : x ∈ Metric.ball c δ
  · refine (hnear' x hxb).trans ?_
    rw [neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have h1 : g x ≤ g m := hmS ⟨hx, hxb⟩
  have h2 : (x - c) ^ 2 ≤ (b - a) ^ 2 :=
    sq_le_sq' (by linarith [hx.1, hc.2]) (by linarith [hx.2, hc.1])
  have h3 : min (-k / 4) ((g c - g m) / (b - a) ^ 2) * (x - c) ^ 2 ≤ g c - g m := by
    refine (mul_le_mul (min_le_right _ _) h2 (sq_nonneg _)
      (div_pos hgap (pow_pos hab 2)).le).trans_eq ?_
    exact div_mul_cancel₀ _ (pow_ne_zero 2 hab.ne')
  linarith

/-- **Laplace's method**: for a continuous function on `[a, b]` with a unique, nondegenerate
maximum at an interior point `c`, `∫_a^b e^{g/T} ~ √(2πT/|g''(c)|) e^{g(c)/T}` as `T → 0⁺`. -/
theorem isEquivalent_integral_exp_div (hg : ContinuousOn g (Icc a b)) (hc : c ∈ Ioo a b)
    (hmax : ∀ x ∈ Icc a b, x ≠ c → g x < g c) (h2 : ContDiffAt ℝ 2 g c)
    (hd : deriv (deriv g) c < 0) :
    (fun T => ∫ x in a..b, Real.exp (g x / T)) ~[𝓝[>] 0]
      fun T => √(2 * Real.pi * T / |deriv (deriv g) c|) * Real.exp (g c / T) := by
  set k := deriv (deriv g) c with hk
  have h1 : deriv g c = 0 := by
    refine IsLocalMax.deriv_eq_zero ?_
    filter_upwards [Ioo_mem_nhds hc.1 hc.2] with x hx
    rcases eq_or_ne x c with rfl | hxc
    · exact le_rfl
    · exact (hmax x (Ioo_subset_Icc_self hx) hxc).le
  have ho := isLittleO_sub_sq h2 h1 hd.ne
  obtain ⟨κ, hκ, hbound⟩ := exists_le_neg_mul_sq hg hc hmax hd ho
  have hab : a ≤ b := (hc.1.trans hc.2).le
  set I : ℝ → Set ℝ := fun T => Ioc ((a - c) / √T) ((b - c) / √T) with hI
  set f : ℝ → ℝ → ℝ := fun T u => Real.exp ((g (c + √T * u) - g c) / T) with hf
  have hmem : ∀ T, 0 < T → ∀ u ∈ I T, c + √T * u ∈ Icc a b := by
    intro T hT u hu
    have hs := Real.sqrt_pos.2 hT
    have h3 := (div_lt_iff₀ hs).1 hu.1
    have h4 := (le_div_iff₀ hs).1 hu.2
    constructor <;> linarith
  -- the rescaled integrals converge to a Gaussian integral
  have hlim : Tendsto (fun T => ∫ u, (I T).indicator (f T) u) (𝓝[>] 0)
      (𝓝 (∫ u, Real.exp (-(-k / 2) * u ^ 2))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => Real.exp (-κ * u ^ 2))
      ?_ ?_ (integrable_exp_neg_mul_sq hκ) (ae_of_all _ fun u => ?_)
    · filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
      refine (aestronglyMeasurable_indicator_iff measurableSet_Ioc).2
        (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc)
      exact (((hg.comp (by fun_prop) (hmem T hT)).sub continuousOn_const).div_const T).rexp
    · filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
      refine ae_of_all _ fun u => ?_
      rw [norm_indicator_eq_indicator_norm]
      refine indicator_apply_le' (fun hu => ?_) fun _ => (Real.exp_pos _).le
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp, div_le_iff₀ hT]
      refine (hbound _ (hmem T hT u hu)).trans_eq ?_
      rw [add_sub_cancel_left, mul_pow, Real.sq_sqrt hT.le]
      ring
    have h0 : Tendsto (fun T : ℝ => √T) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
        exact Real.sqrt_pos.2 hT
    have h0' : Tendsto (fun T : ℝ => √T) (𝓝[>] 0) (𝓝 0) := h0.mono_right nhdsWithin_le_nhds
    have hev : ∀ᶠ T in 𝓝[>] (0 : ℝ), u ∈ I T := by
      have hu : Tendsto (fun T : ℝ => √T * u) (𝓝[>] 0) (𝓝 0) := by
        simpa using h0'.mul_const u
      filter_upwards [hu.eventually (Ioo_mem_nhds (sub_neg.2 hc.1) (sub_pos.2 hc.2)),
        self_mem_nhdsWithin] with T h hT
      have hs := Real.sqrt_pos.2 (show 0 < T from hT)
      rw [hI]
      exact ⟨(div_lt_iff₀ hs).2 (by linarith [h.1]), (le_div_iff₀ hs).2 (by linarith [h.2])⟩
    have hquot : Tendsto (fun T => (g (c + √T * u) - g c - k / 2 * (√T * u) ^ 2)
        / (√T * u) ^ 2 * u ^ 2 + k / 2 * u ^ 2) (𝓝[>] 0) (𝓝 (0 * u ^ 2 + k / 2 * u ^ 2)) := by
      have hu : Tendsto (fun T : ℝ => c + √T * u) (𝓝[>] 0) (𝓝 c) := by
        simpa using (h0'.mul_const u).const_add c
      refine ((Tendsto.mul_const _ ?_).add_const _)
      refine (ho.tendsto_div_nhds_zero.comp hu).congr fun T => ?_
      rw [Function.comp_apply, add_sub_cancel_left, hk]
    rw [zero_mul, zero_add] at hquot
    have hval : -(-k / 2) * u ^ 2 = k / 2 * u ^ 2 := by ring
    rw [hval]
    refine ((Real.continuous_exp.tendsto _).comp hquot).congr' ?_
    filter_upwards [hev, self_mem_nhdsWithin] with T hu (hT : 0 < T)
    rw [indicator_of_mem hu, Function.comp_apply, hf]
    congr 1
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    have hs := (Real.sqrt_pos.2 hT).ne'
    have hsq := Real.sq_sqrt hT.le
    have hT0 := hT.ne'
    rw [mul_pow, hsq]
    field_simp
    ring
  -- substitution `x = c + √T u`
  have hsubst : ∀ T, 0 < T → ∫ x in a..b, Real.exp (g x / T)
      = √T * Real.exp (g c / T) * ∫ u, (I T).indicator (f T) u := by
    intro T hT
    have hs := Real.sqrt_pos.2 hT
    have hle : (a - c) / √T ≤ (b - c) / √T :=
      div_le_div_of_nonneg_right (by linarith) hs.le
    have h3 := intervalIntegral.integral_comp_add_mul (a := (a - c) / √T) (b := (b - c) / √T)
      (fun x => Real.exp ((g x - g c) / T)) hs.ne' c
    rw [mul_div_cancel₀ _ hs.ne', mul_div_cancel₀ _ hs.ne', add_sub_cancel, add_sub_cancel,
      smul_eq_mul] at h3
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hle]
    simp only [hf]
    rw [h3, mul_comm (√T), mul_assoc, mul_inv_cancel_left₀ hs.ne',
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have hG : ∫ u, Real.exp (-(-k / 2) * u ^ 2) = √(2 * Real.pi / |k|) := by
    rw [integral_gaussian, abs_of_neg hd]
    congr 1
    field_simp
  have hG0 : 0 < √(2 * Real.pi / |k|) :=
    Real.sqrt_pos.2 (div_pos Real.two_pi_pos (abs_pos.2 hd.ne))
  refine isEquivalent_of_tendsto_one ?_
  have hratio := hlim.div_const (√(2 * Real.pi / |k|))
  rw [hG, div_self hG0.ne'] at hratio
  refine hratio.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
  have hsplit : √(2 * Real.pi * T / |k|) = √T * √(2 * Real.pi / |k|) := by
    rw [← Real.sqrt_mul hT.le]
    congr 1
    ring
  have hs := (Real.sqrt_pos.2 hT).ne'
  have he := (Real.exp_pos (g c / T)).ne'
  have h0 := hG0.ne'
  rw [Pi.div_apply, hsubst T hT, hsplit]
  field_simp

end PhysicsMath.Mathematics
