module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A primitive followed along a curve

For a function `f` that is continuous on an open set `U` of the line and a differentiable `u` that
maps an interval into `U`, the integral `∫_{u(l₁)}^{u(l)} f` is differentiable in `l`. Pure
analysis; no physical assumption is used.

## Main results
- `uIcc_subset_of_continuousOn`
- `hasDerivAt_integral_along`: `d/dl ∫_{u(l₁)}^{u(l)} f = f (u l) · u' l`
-/

@[expose] public section

open Set MeasureTheory

namespace PhysicsMath.Mathematics

/-- A set that contains the values of a continuous function on `[l₁, l₂]` contains every number
between two of them. -/
theorem uIcc_subset_of_continuousOn {u : ℝ → ℝ} {U : Set ℝ} {l₁ l₂ l m : ℝ}
    (hu : ContinuousOn u (Icc l₁ l₂)) (hU : MapsTo u (Icc l₁ l₂) U) (hl : l ∈ Icc l₁ l₂)
    (hm : m ∈ Icc l₁ l₂) : uIcc (u l) (u m) ⊆ U := by
  have h : uIcc l m ⊆ Icc l₁ l₂ := uIcc_subset_Icc hl hm
  exact (intermediate_value_uIcc (hu.mono h)).trans (hU.mono_left h).image_subset

/-- **The chain rule for a primitive along a curve**. -/
theorem hasDerivAt_integral_along {f u : ℝ → ℝ} {U : Set ℝ} {l₁ l₂ l u' : ℝ} (hU : IsOpen U)
    (hf : ContinuousOn f U) (hu : ContinuousOn u (Icc l₁ l₂)) (hmaps : MapsTo u (Icc l₁ l₂) U)
    (h₁ : l₁ ∈ Icc l₁ l₂) (hl : l ∈ Icc l₁ l₂) (hd : HasDerivAt u u' l) :
    HasDerivAt (fun l => ∫ x in u l₁..u l, f x) (f (u l) * u') l := by
  have hsub := uIcc_subset_of_continuousOn hu hmaps h₁ hl
  have hmem : u l ∈ U := hmaps hl
  exact (intervalIntegral.integral_hasDerivAt_right
    (hf.mono hsub).intervalIntegrable (hf.stronglyMeasurableAtFilter hU _ hmem)
    (hf.continuousAt (hU.mem_nhds hmem))).comp l hd

end PhysicsMath.Mathematics
