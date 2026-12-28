module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import PhysicsMath.Mathematics.DrivenEquation

/-!
# Volterra equations with kernels that tend to a constant

Continuous functions `β n` with values in a Banach space, bounded on `[0, T]` uniformly in `n`,
that solve `β n s = b + ∫₀ˢ A (β n r) + ∫₀ˢ G n (s - r) (β n r) dr`, tend uniformly on `[0, T]`
to the solution of `c s = b + ∫₀ˢ (A + G₀) (c r) dr` if the operators `G n` are bounded on `[0, T]`
uniformly in `n` and tend to the constant `G₀` at every positive time. Also: the exchange of the
order of integration over a triangle that turns an equation with memory into such an equation.
Pure analysis; no physical assumption is used.

## Main results
- `tendstoUniformlyOn_of_volterra`
- `integral_integral_memory`: `∫₀ˢ ∫₀ʳ K(r - q) b q dq dr = ∫₀ˢ (∫₀^{s-q} K) b q dq`
-/

@[expose] public section

open MeasureTheory Set Filter Real intervalIntegral
open scoped Topology

namespace PhysicsMath.Mathematics

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Exchange of the order of integration** over a triangle for a memory term. -/
theorem integral_integral_memory {K : ℝ → F →L[ℝ] F} {b : ℝ → F} (hK : Continuous K)
    (hb : Continuous b) {s : ℝ} (hs : 0 ≤ s) :
    ∫ r in 0..s, ∫ q in 0..r, K (r - q) (b q)
      = ∫ q in 0..s, (∫ u in 0..s - q, K u) (b q) := by
  set f : ℝ → ℝ → F := fun r q => if q ≤ r then K (r - q) (b q) else 0 with hf
  have hc : Continuous fun z : ℝ × ℝ => K (z.1 - z.2) (b z.2) := by fun_prop
  have hfm : StronglyMeasurable (Function.uncurry f) := by
    have : Function.uncurry f = {z : ℝ × ℝ | z.2 ≤ z.1}.indicator
        fun z => K (z.1 - z.2) (b z.2) := by
      funext z
      simp [hf, Function.uncurry, indicator_apply]
    rw [this]
    exact hc.stronglyMeasurable.indicator (measurableSet_le measurable_snd measurable_fst)
  have hint : Integrable (Function.uncurry f)
      ((volume.restrict (Ioc 0 s)).prod (volume.restrict (Ioc 0 s))) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc
      : IsCompact (Icc (0 : ℝ) s ×ˢ Icc (0 : ℝ) s)).exists_bound_of_continuousOn hc.continuousOn
    refine Integrable.mono' (integrable_const (max C 0)) hfm.aestronglyMeasurable ?_
    rw [Measure.prod_restrict]
    refine (ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)).2
      (Eventually.of_forall fun z hz => ?_)
    simp only [Function.uncurry, hf]
    split_ifs
    · exact (hC z ⟨Ioc_subset_Icc_self hz.1, Ioc_subset_Icc_self hz.2⟩).trans (le_max_left _ _)
    · simp
  have h1 : ∫ r in 0..s, ∫ q in 0..r, K (r - q) (b q) = ∫ r in 0..s, ∫ q in 0..s, f r q := by
    refine integral_congr fun r hr => ?_
    rw [uIcc_of_le hs] at hr
    have h : Ioc 0 s ∩ Iic r = Ioc 0 r := by rw [Ioc_inter_Iic, min_eq_right hr.2]
    rw [integral_of_le hr.1, integral_of_le hs, ← h, ← setIntegral_indicator measurableSet_Iic]
    exact setIntegral_congr_fun measurableSet_Ioc fun q _ => by
      simp [hf, indicator_apply]
  have h2 : ∫ q in 0..s, (∫ u in 0..s - q, K u) (b q) = ∫ q in 0..s, ∫ r in 0..s, f r q := by
    refine integral_congr_ae (Eventually.of_forall fun q hq => ?_)
    rw [uIoc_of_le hs] at hq
    have h3 : (∫ u in 0..s - q, K u) (b q) = ∫ r in q..s, K (r - q) (b q) := by
      rw [ContinuousLinearMap.intervalIntegral_apply (hK.intervalIntegrable _ _),
        integral_comp_sub_right (fun u => K u (b q)), sub_self]
    rw [h3, integral_of_le hq.2, integral_of_le hs]
    have h4 : ∫ r in Ioc 0 s, f r q = ∫ r in Ioc 0 s, (Ici q).indicator
        (fun r => K (r - q) (b q)) r :=
      setIntegral_congr_fun measurableSet_Ioc fun r _ => by simp [hf, indicator_apply]
    have h5 : Ioc 0 s ∩ Ici q = Icc q s := by
      ext r
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hq.1.trans_le h.1, h.2⟩, h.1⟩⟩
    rw [h4, setIntegral_indicator measurableSet_Ici, h5, integral_Icc_eq_integral_Ioc]
  rw [h1, h2, integral_of_le hs]
  simp only [integral_of_le hs]
  exact integral_integral_swap hint

/-- **Kernels that tend to a constant**: the solutions of the Volterra equations tend uniformly to
the solution of the equation with the limit kernel. -/
theorem tendstoUniformlyOn_of_volterra {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {A G₀ : F →L[ℝ] F} {G : α → ℝ → F →L[ℝ] F} {β : α → ℝ → F} {c : ℝ → F} {b : F} {T C Cβ : ℝ}
    (hG : ∀ n, Continuous (G n)) (hβ : ∀ n, Continuous (β n)) (hc : Continuous c)
    (heq : ∀ᶠ n in l, ∀ s ∈ Icc 0 T,
      β n s = b + (∫ r in 0..s, A (β n r)) + ∫ r in 0..s, G n (s - r) (β n r))
    (hceq : ∀ s ∈ Icc 0 T, c s = b + ∫ r in 0..s, (A + G₀) (c r))
    (hlim : ∀ s ∈ Ioc 0 T, Tendsto (fun n => G n s) l (𝓝 G₀))
    (hbound : ∀ᶠ n in l, ∀ s ∈ Icc 0 T, ‖G n s‖ ≤ C)
    (hβb : ∀ᶠ n in l, ∀ s ∈ Icc 0 T, ‖β n s‖ ≤ Cβ) :
    TendstoUniformlyOn β c l (Icc 0 T) := by
  rcases lt_or_ge T 0 with hT | hT
  · rw [Icc_eq_empty hT.not_ge]
    exact tendstoUniformlyOn_empty
  set e : α → ℝ := fun n => ∫ s in 0..T, ‖G n s - G₀‖ with he
  have he0 : Tendsto e l (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := volume) (a := 0) (b := T)
      (l := l) (F := fun n s => ‖G n s - G₀‖) (f := fun _ => 0) (fun _ => C + ‖G₀‖)
      (Eventually.of_forall fun n => by
        have := hG n
        exact Continuous.aestronglyMeasurable (by fun_prop))
      (hbound.mono fun n hn => ae_of_all _ fun s hs => by
        rw [uIoc_of_le hT] at hs
        rw [norm_norm]
        exact (norm_sub_le _ _).trans (add_le_add_left (hn s (Ioc_subset_Icc_self hs)) _))
      intervalIntegrable_const
      (ae_of_all _ fun s hs => by
        rw [uIoc_of_le hT] at hs
        simpa using ((hlim s hs).sub_const G₀).norm)
    simpa using h
  set L := ‖A‖ + ‖G₀‖ with hL
  have key : ∀ᶠ n in l, ∀ t ∈ Icc 0 T, ‖β n t - c t‖ ≤ Cβ * e n * exp (L * T) := by
    filter_upwards [heq, hβb] with n hn hb t ht
    have hGn := hG n
    have hβn := hβ n
    have hCβ : 0 ≤ Cβ := (norm_nonneg _).trans (hb 0 ⟨le_rfl, hT⟩)
    have he' : 0 ≤ e n := integral_nonneg hT fun _ _ => norm_nonneg _
    have h := le_mul_exp_of_le_add_integral_Icc (f := fun s => ‖β n s - c s‖) (T := T)
      (A := Cβ * e n) (c := L) (by fun_prop) (by positivity) (fun _ _ => norm_nonneg _)
      (fun s hs => ?_) ht
    · exact h.trans (mul_le_mul_of_nonneg_left
        (exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 (by positivity))) (by positivity))
    have i1 : IntervalIntegrable (fun r => (G n (s - r) - G₀) (β n r)) volume 0 s :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have i2 : IntervalIntegrable (fun r => (A + G₀) (β n r - c r)) volume 0 s :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hdiff : β n s - c s = (∫ r in 0..s, (G n (s - r) - G₀) (β n r))
        + ∫ r in 0..s, (A + G₀) (β n r - c r) := by
      have i3 : IntervalIntegrable (fun r => A (β n r)) volume 0 s :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have i4 : IntervalIntegrable (fun r => G n (s - r) (β n r)) volume 0 s :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have i5 : IntervalIntegrable (fun r => (A + G₀) (c r)) volume 0 s :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      rw [hn s hs, hceq s hs, ← intervalIntegral.integral_add i1 i2, add_assoc,
        ← intervalIntegral.integral_add i3 i4, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub (i3.add i4) i5]
      refine integral_congr fun r _ => ?_
      simp only [_root_.add_apply, _root_.sub_apply, map_sub]
      abel
    have h1 : ‖∫ r in 0..s, (G n (s - r) - G₀) (β n r)‖ ≤ Cβ * e n := by
      have h2 : ‖∫ r in 0..s, (G n (s - r) - G₀) (β n r)‖
          ≤ ∫ r in 0..s, Cβ * ‖G n (s - r) - G₀‖ := by
        refine norm_integral_le_of_norm_le hs.1 (ae_of_all _ fun r hr => ?_)
          (Continuous.intervalIntegrable (by fun_prop) _ _)
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hb r ⟨hr.1.le, hr.2.trans hs.2⟩) (norm_nonneg _)
      rw [intervalIntegral.integral_const_mul,
        integral_comp_sub_left (fun u => ‖G n u - G₀‖), sub_self, sub_zero] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left (integral_mono_interval le_rfl hs.1 hs.2
        (ae_of_all _ fun _ => norm_nonneg _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)) hCβ)
    rw [hdiff]
    refine (norm_add_le _ _).trans (add_le_add h1 ?_)
    refine norm_integral_le_of_norm_le hs.1 (ae_of_all _ fun r _ => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    exact ((A + G₀).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _))
  have h0 : Tendsto (fun n => Cβ * e n * exp (L * T)) l (𝓝 0) := by
    simpa using (he0.const_mul Cβ).mul_const (exp (L * T))
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  filter_upwards [key, h0.eventually_lt_const hε] with n hn hn' t ht
  rw [dist_comm, dist_eq_norm]
  exact (hn t ht).trans_lt hn'

end PhysicsMath.Mathematics
