module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Integrals over `(0, 1]` with a parameter on a half line

Differentiation and continuity of `t ↦ ∫₀¹ F(t, μ) dμ` for a parameter `t ≥ 0`, with bounds that
are only needed for `0 < μ ≤ 1`. Pure analysis; no physical assumption is used.

## Main results
- `hasDerivAt_integral_zero_one`, `continuousOn_integral_zero_one`
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology Interval

namespace PhysicsMath.Mathematics

variable {τ : ℝ}

/-- Differentiation under the integral over `(0, 1]`, away from the end `τ = 0`, for a bounded
derivative. -/
theorem hasDerivAt_integral_zero_one {F F' : ℝ → ℝ → ℝ} {bound : ℝ → ℝ} (hτ : 0 < τ)
    (hF : ∀ t, 0 < t → IntervalIntegrable (F t) volume 0 1)
    (hF' : AEStronglyMeasurable (F' τ) (volume.restrict (Ι 0 1)))
    (hb : ∀ t, τ / 2 < t → ∀ μ ∈ Ioc (0 : ℝ) 1, |F' t μ| ≤ bound μ)
    (hbi : IntervalIntegrable bound volume 0 1)
    (hd : ∀ t, ∀ μ ∈ Ioc (0 : ℝ) 1, HasDerivAt (fun t => F t μ) (F' t μ) t) :
    HasDerivAt (fun t => ∫ μ in (0 : ℝ)..1, F t μ) (∫ μ in (0 : ℝ)..1, F' τ μ) τ :=
  (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := bound)
    (s := Ioi (τ / 2)) (Ioi_mem_nhds (half_lt_self hτ))
    ((eventually_gt_nhds hτ).mono fun t ht => (hF t ht).aestronglyMeasurable_restrict_uIoc)
    (hF τ hτ) hF'
    (ae_of_all _ fun μ hμ t ht => by
      rw [uIoc_of_le zero_le_one] at hμ
      exact hb t ht μ hμ) hbi
    (ae_of_all _ fun μ hμ t _ => by
      rw [uIoc_of_le zero_le_one] at hμ
      exact hd t μ hμ)).2

/-- Continuity of an integral over `(0, 1]` down to the end of the half line. -/
theorem continuousOn_integral_zero_one {F : ℝ → ℝ → ℝ} {C : ℝ}
    (hF : ∀ t, 0 ≤ t → IntervalIntegrable (F t) volume 0 1)
    (hb : ∀ t, 0 ≤ t → ∀ μ ∈ Ioc (0 : ℝ) 1, |F t μ| ≤ C)
    (hc : ∀ μ ∈ Ioc (0 : ℝ) 1, Continuous fun t => F t μ) :
    ContinuousOn (fun t => ∫ μ in (0 : ℝ)..1, F t μ) (Ici 0) := by
  intro x _
  refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ => C)
    (eventually_mem_nhdsWithin.mono fun t ht => (hF t ht).aestronglyMeasurable_restrict_uIoc)
    (eventually_mem_nhdsWithin.mono fun t ht => ae_of_all _ fun μ hμ => ?_)
    intervalIntegrable_const (ae_of_all _ fun μ hμ => ?_)
  · rw [uIoc_of_le zero_le_one] at hμ
    exact hb t ht μ hμ
  · rw [uIoc_of_le zero_le_one] at hμ
    exact (hc μ hμ).continuousWithinAt

end PhysicsMath.Mathematics
