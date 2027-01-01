module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Limits of integrals over an interval of bounded functions

If continuous functions are bounded by the same constant on `[a, b]` and converge at every inner
point, their integrals over `[a, b]` converge. Pure analysis; no physical assumption is used.

## Main results
- `tendsto_intervalIntegral_of_bounded`
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace PhysicsMath.Mathematics

/-- **Dominated convergence with a constant bound** on an interval. -/
theorem tendsto_intervalIntegral_of_bounded {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b) (hc : ∀ᶠ i in l, Continuous (F i))
    (hC : ∀ᶠ i in l, ∀ x ∈ Icc a b, |F i x| ≤ C)
    (hf : ∀ x ∈ Ioo a b, Tendsto (fun i => F i x) l (𝓝 (f x))) :
    Tendsto (fun i => ∫ x in a..b, F i x) l (𝓝 (∫ x in a..b, f x)) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (hc.mono fun i hi => hi.aestronglyMeasurable) (hC.mono fun i hi => .of_forall fun x hx => ?_)
    intervalIntegrable_const ?_
  · rw [uIoc_of_le hab] at hx
    exact hi x (Ioc_subset_Icc_self hx)
  · filter_upwards [Measure.ae_ne volume b] with x hx hxab
    rw [uIoc_of_le hab] at hxab
    exact hf x ⟨hxab.1, lt_of_le_of_ne hxab.2 hx⟩

end PhysicsMath.Mathematics
