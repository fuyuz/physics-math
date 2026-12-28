module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Differentiating an integral of a compactly supported function

`d/dt ∫ F(t, y) dy = ∫ ∂ₜF(t, y) dy` for a `C¹` function `F` that vanishes outside a compact set
of `y` for all `t` near the point. Pure analysis; no physical assumption is used.

## Main results
- `hasDerivAt_integral_prod`
-/

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped Topology

namespace PhysicsMath.Mathematics

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y]
  [OpensMeasurableSpace Y]
  {μ : Measure Y} [IsFiniteMeasureOnCompacts μ]

/-- Differentiation under the integral sign for a `C¹` function with compact support in the
second variable, uniformly near `t`. -/
theorem hasDerivAt_integral_prod {F : ℝ × Y → ℝ} (hF : ContDiff ℝ 1 F) {K : Set Y}
    (hK : IsCompact K) {t δ : ℝ} (hδ : 0 < δ) (hs : ∀ s ∈ ball t δ, ∀ y ∉ K, F (s, y) = 0) :
    HasDerivAt (fun s => ∫ y, F (s, y) ∂μ) (∫ y, fderiv ℝ F (t, y) (1, 0) ∂μ) t := by
  have hslice : ∀ s : ℝ, Continuous fun y : Y => (s, y) := fun s =>
    continuous_const.prodMk continuous_id
  have hd : Continuous fun p : ℝ × Y => fderiv ℝ F p (1, 0) :=
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨δ', hδ', hδ'δ⟩ : ∃ δ' : ℝ, 0 < δ' ∧ δ' < δ := ⟨δ / 2, half_pos hδ, half_lt_self hδ⟩
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t δ').prod hK).exists_bound_of_continuousOn
    hd.continuousOn
  have h0 : ∀ s ∈ ball t δ, ∀ y ∉ K, fderiv ℝ F (s, y) (1, 0) = 0 := by
    intro s hsb y hy
    have h : F =ᶠ[𝓝 (s, y)] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_ball.prod hK.isClosed.isOpen_compl).mem_nhds ⟨hsb, hy⟩] with p hp
      exact hs _ hp.1 _ hp.2
    rw [h.fderiv_eq]
    simp
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun s y => F (s, y)) (F' := fun s y => fderiv ℝ F (s, y) (1, 0))
    (bound := K.indicator fun _ => C) (ball_mem_nhds t hδ')
    (Eventually.of_forall fun s => (hF.continuous.comp (hslice s)).aestronglyMeasurable)
    ((hF.continuous.comp (hslice t)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun y hy => hs t (mem_ball_self hδ) y hy))
    (hd.comp (hslice t)).aestronglyMeasurable (ae_of_all _ fun y s hsb => ?_)
    (IntegrableOn.integrable_indicator (integrableOn_const hK.measure_lt_top.ne)
      hK.isClosed.measurableSet) (ae_of_all _ fun y s _ => ?_)).2
  · by_cases hy : y ∈ K
    · rw [indicator_of_mem hy]
      exact hC (s, y) ⟨ball_subset_closedBall hsb, hy⟩
    · rw [indicator_of_notMem hy, h0 s (ball_subset_ball hδ'δ.le hsb) y hy, norm_zero]
  · have h1 : HasDerivAt (fun u : ℝ => (u, y)) (1, 0) s :=
      (hasDerivAt_id' s).prodMk (hasDerivAt_const s y)
    exact (hF.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s h1

end PhysicsMath.Mathematics
