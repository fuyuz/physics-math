module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Probability.HasLaw

/-!
# The law of a pointwise limit

If random variables `X n` all have the law `μ` and converge pointwise to `X`, then `X` has the
law `μ`.

## Main results
- `hasLaw_of_tendsto`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace PhysicsMath.Mathematics

/-- **The law of a pointwise limit** of random variables that all have the law `μ` is `μ`. -/
theorem hasLaw_of_tendsto {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] [MetricSpace E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {X : ℕ → Ω → E} {Y : Ω → E} (hX : ∀ n, HasLaw (X n) μ P)
    (hY : AEMeasurable Y P) (h : ∀ ω, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) :
    HasLaw Y μ P := by
  refine ⟨hY, ?_⟩
  have h1 : IsFiniteMeasure (P.map Y) := Measure.isFiniteMeasure_map P Y
  have h2 : IsFiniteMeasure μ := by
    rw [← (hX 0).map_eq]
    exact Measure.isFiniteMeasure_map P (X 0)
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  have hf : Continuous f := f.continuous
  obtain ⟨M, hM⟩ := hf.bounded_above_of_compact_support f.hasCompactSupport
  rw [integral_map hY hf.aestronglyMeasurable]
  have hlim : Tendsto (fun n => ∫ ω, f (X n ω) ∂P) atTop (𝓝 (∫ ω, f (Y ω) ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun n => (hf.measurable.comp_aemeasurable (hX n).aemeasurable).aestronglyMeasurable)
      (integrable_const M) (fun n => ae_of_all _ fun ω => hM _)
      (ae_of_all _ fun ω => (hf.tendsto _).comp (h ω))
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n => ?_)
  rw [← (hX n).map_eq]
  exact integral_map (hX n).aemeasurable hf.aestronglyMeasurable

end PhysicsMath.Mathematics
