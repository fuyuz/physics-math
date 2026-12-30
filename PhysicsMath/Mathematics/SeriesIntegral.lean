module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integrating a series whose absolute values have a bounded sum

On a finite measure space, a series of measurable functions with `∑ |F i x| ≤ K` almost
everywhere may be integrated term by term. Pure analysis; no physical assumption is used.

## Main results
- `hasSum_integral_of_tsum_norm_le`
-/

@[expose] public section

open MeasureTheory Filter

namespace PhysicsMath.Mathematics

/-- A series with `∑ |F i x| ≤ K` on a finite measure space: every term and the sum are
integrable, and the series of the integrals is the integral of the sum. -/
theorem hasSum_integral_of_tsum_norm_le {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {μ : Measure α} [IsFiniteMeasure μ] {F : ι → α → ℝ} {K : ℝ}
    (hmeas : ∀ i, AEStronglyMeasurable (F i) μ)
    (h : ∀ᵐ x ∂μ, (Summable fun i => ‖F i x‖) ∧ ∑' i, ‖F i x‖ ≤ K) :
    (∀ i, Integrable (F i) μ) ∧ Integrable (fun x => ∑' i, F i x) μ ∧
      HasSum (fun i => ∫ x, F i x ∂μ) (∫ x, ∑' i, F i x ∂μ) := by
  have hint : ∀ i, Integrable (F i) μ := fun i =>
    .of_bound (hmeas i) K <| h.mono fun x hx =>
      (hx.1.le_tsum i fun _ _ => norm_nonneg _).trans hx.2
  have hsum : Integrable (fun x => ∑' i, F i x) μ := by
    refine .of_bound (aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun s x => ∑ i ∈ s, F i x)
      (fun s => Finset.aestronglyMeasurable_fun_sum s fun i _ => hmeas i)
      (h.mono fun x hx => hx.1.of_norm.hasSum)) K (h.mono fun x hx => ?_)
    exact (norm_tsum_le_tsum_norm hx.1).trans hx.2
  refine ⟨hint, hsum, hasSum_integral_of_summable_integral_norm hint ?_⟩
  refine summable_of_sum_le (c := ∫ _, K ∂μ) (fun i => integral_nonneg fun _ => norm_nonneg _)
    fun s => ?_
  rw [← integral_finsetSum s fun i _ => (hint i).norm]
  refine integral_mono_ae (integrable_finsetSum s fun i _ => (hint i).norm) (integrable_const K)
    (h.mono fun x hx => ?_)
  exact (hx.1.sum_le_tsum s fun _ _ => norm_nonneg _).trans hx.2

end PhysicsMath.Mathematics
