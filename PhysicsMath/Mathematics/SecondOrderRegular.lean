module

public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import PhysicsMath.Mathematics.SecondOrderLinear

/-!
# The second derivative where the coefficient is locally constant

A solution of `ψ'' = qψ` outside a countable set has a second derivative at every point near which
`q` is constant; `IsSecondOrderSolution.hasDerivAt_deriv` needs a coefficient that is continuous
everywhere. Pure mathematics.

## Main results
- `IsSecondOrderSolution.hasDerivAt_deriv_of_eventually_eq`
-/

@[expose] public section

open Set Filter Topology MeasureTheory intervalIntegral

namespace PhysicsMath.Mathematics.IsSecondOrderSolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {q : ℝ → ℝ} {ψ φ : ℝ → E}

/-- **The equation holds at every point near which the coefficient is constant.** -/
theorem hasDerivAt_deriv_of_eventually_eq (h : IsSecondOrderSolution q ψ φ) {c z : ℝ}
    (hq : ∀ᶠ y in 𝓝 z, q y = c) : HasDerivAt φ (c • ψ z) z := by
  obtain ⟨s, hs, he⟩ := h.equation
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 hq
  have hcψ : Continuous fun y => c • ψ y := h.continuous.const_smul c
  have e : φ =ᶠ[𝓝 z] fun y => φ z + ∫ t in z..y, c • ψ t := by
    filter_upwards [Metric.ball_mem_nhds z hε] with y hy
    have hsub : uIcc z y ⊆ Metric.ball z ε := by
      rw [← segment_eq_uIcc]
      exact (convex_ball z ε).segment_subset (Metric.mem_ball_self hε) hy
    have := integral_eq_of_hasDerivAt_off_countable φ (fun t => c • ψ t) hs
      h.continuous_deriv.continuousOn (a := z) (b := y)
      (fun t ht => by
        rw [← hb t (hsub (Ioo_subset_Icc_self ht.1))]
        exact he t ht.2)
      (hcψ.intervalIntegrable _ _)
    rw [this, add_sub_cancel]
  exact ((hcψ.integral_hasStrictDerivAt z z).hasDerivAt.const_add (φ z)).congr_of_eventuallyEq e

end PhysicsMath.Mathematics.IsSecondOrderSolution
