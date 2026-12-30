module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Integrals of nonnegative derivatives over the line

A nonnegative derivative of a function with limits at both ends is integrable, and its integral is
the difference of the limits. Pure analysis; no physical assumption is used.

## Main results
- `integrable_of_hasDerivAt_of_nonneg_of_tendsto`
- `integral_eq_sub_of_hasDerivAt_of_nonneg_of_tendsto`
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace PhysicsMath.Mathematics

variable {g g' : ℝ → ℝ} {l r : ℝ}

/-- A continuous nonnegative derivative of a function with limits at both ends is integrable. -/
theorem integrable_of_hasDerivAt_of_nonneg_of_tendsto (hd : ∀ x, HasDerivAt g (g' x) x)
    (hc : Continuous g') (h0 : ∀ x, 0 ≤ g' x) (hbot : Tendsto g atBot (𝓝 l))
    (htop : Tendsto g atTop (𝓝 r)) : Integrable g' := by
  refine integrable_of_intervalIntegral_norm_tendsto (l := atTop) (a := fun n : ℝ => -n)
    (b := fun n : ℝ => n) (r - l) (fun n => hc.integrableOn_Ioc) tendsto_neg_atTop_atBot
    tendsto_id ?_
  refine (htop.sub (hbot.comp tendsto_neg_atTop_atBot)).congr fun n => ?_
  simp only [Function.comp_apply, Real.norm_of_nonneg (h0 _)]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable _ _)).symm

/-- The integral of such a derivative is the difference of the limits. -/
theorem integral_eq_sub_of_hasDerivAt_of_nonneg_of_tendsto (hd : ∀ x, HasDerivAt g (g' x) x)
    (hc : Continuous g') (h0 : ∀ x, 0 ≤ g' x) (hbot : Tendsto g atBot (𝓝 l))
    (htop : Tendsto g atTop (𝓝 r)) : ∫ x, g' x = r - l :=
  integral_of_hasDerivAt_of_tendsto hd
    (integrable_of_hasDerivAt_of_nonneg_of_tendsto hd hc h0 hbot htop) hbot htop

end PhysicsMath.Mathematics
