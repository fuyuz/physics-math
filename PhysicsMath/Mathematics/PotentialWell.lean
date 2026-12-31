module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Trapping in a potential well

A continuous function on the line that starts between `a` and `b` and only takes values where
`U ≤ E`, with `U a > E` and `U b > E`, stays between `a` and `b`. Pure analysis; no physical
assumption is used.

## Main results
- `mem_Ioo_of_potential_le`
-/

@[expose] public section

open Set

namespace PhysicsMath.Mathematics

/-- **Trapping**: a continuous `y` cannot cross a point where `U` exceeds its bound along `y`. -/
theorem mem_Ioo_of_potential_le {y U : ℝ → ℝ} {a b E : ℝ} (hy : Continuous y)
    (h0 : y 0 ∈ Ioo a b) (hU : ∀ t, U (y t) ≤ E) (ha : E < U a) (hb : E < U b) (t : ℝ) :
    y t ∈ Ioo a b := by
  have avoid : ∀ c, E < U c → ∀ t₁ t₂, y t₁ ≤ c → c ≤ y t₂ → False := by
    intro c hc t₁ t₂ h1 h2
    obtain ⟨s, hs⟩ := intermediate_value_univ t₁ t₂ hy ⟨h1, h2⟩
    exact (hs ▸ hU s).not_gt hc
  refine ⟨lt_of_not_ge fun h => ?_, lt_of_not_ge fun h => ?_⟩
  · exact avoid a ha t 0 h h0.1.le
  · exact avoid b hb 0 t h0.2.le h

end PhysicsMath.Mathematics
