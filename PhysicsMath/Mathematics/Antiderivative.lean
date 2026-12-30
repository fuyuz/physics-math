module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth antiderivatives

Pure analysis; no physical assumption is used.

## Main results
- `exists_hasDerivAt_of_contDiffOn`: a smooth function on an open interval has a smooth
  antiderivative
-/

@[expose] public section

open scoped ContDiff Interval
open MeasureTheory

namespace PhysicsMath.Mathematics

/-- A smooth function on an open preconnected set of reals has a smooth antiderivative there. -/
theorem exists_hasDerivAt_of_contDiffOn {I : Set ℝ} (hI : IsOpen I) (hI' : IsPreconnected I)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g I) :
    ∃ G : ℝ → ℝ, ContDiffOn ℝ ∞ G I ∧ ∀ t ∈ I, HasDerivAt G (g t) t := by
  rcases I.eq_empty_or_nonempty with hI0 | ⟨t₀, ht₀⟩
  · exact ⟨0, by simp [hI0], by simp [hI0]⟩
  set G : ℝ → ℝ := fun t => ∫ s in t₀..t, g s with hG
  have hd : ∀ t ∈ I, HasDerivAt G (g t) t := fun t ht => by
    have hsub : [[t₀, t]] ⊆ I := hI'.ordConnected.uIcc_subset ht₀ ht
    exact intervalIntegral.integral_hasDerivAt_right
      (hg.continuousOn.mono hsub).intervalIntegrable
      (hg.continuousOn.stronglyMeasurableAtFilter hI t ht)
      (hg.continuousOn.continuousAt (hI.mem_nhds ht))
  refine ⟨G, ?_, hd⟩
  rw [contDiffOn_infty_iff_deriv_of_isOpen hI]
  exact ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt,
    hg.congr fun t ht => (hd t ht).deriv⟩

end PhysicsMath.Mathematics
