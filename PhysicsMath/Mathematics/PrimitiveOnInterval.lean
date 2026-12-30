module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Primitives of functions that are continuous on an open interval

## Main results
- `hasDerivAt_integral_of_continuousOn`: `t ↦ ∫ₐᵗ f` has the derivative `f t`
-/

@[expose] public section

open Set MeasureTheory intervalIntegral
open scoped Interval

namespace PhysicsMath.Mathematics

/-- The derivative of `t ↦ ∫ₐᵗ f` for a function that is continuous on an open interval around
`a`. -/
theorem hasDerivAt_integral_of_continuousOn {I : Set ℝ} (hI : IsOpen I) (hI' : IsPreconnected I)
    {a : ℝ} (ha : a ∈ I) {f : ℝ → ℝ} (hf : ContinuousOn f I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun t => ∫ u in a..t, f u) (f t) t := by
  have hsub : uIcc a t ⊆ I := hI'.ordConnected.uIcc_subset ha ht
  exact integral_hasDerivAt_right (hf.mono hsub).intervalIntegrable
    (hf.stronglyMeasurableAtFilter hI t ht) (hf.continuousAt (hI.mem_nhds ht))

end PhysicsMath.Mathematics
