module

public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# The ratio of Poisson of a structure with one degree of freedom

A structure whose shape depends on one angle `θ` has the lengths `L₁ θ` and `L₂ θ` of its cell in
two perpendicular directions. Its **ratio of Poisson** for a small change of the angle is
`ν = -(dL₂/L₂) / (dL₁/L₁)`.

## Physical assumptions
None; this is a definition.

## Main definitions
- `HasPoissonRatio L₁ L₂ θ ν`

## References
- J. N. Grima, K. E. Evans, *Auxetic behavior from rotating squares*, J. Mater. Sci. Lett. **19**,
  1563 (2000)
-/

@[expose] public section

namespace PhysicsMath.Elasticity.FoldedStructures

/-- The structure with the cell lengths `L₁`, `L₂` has in the state `θ` the ratio of Poisson `ν`
for a strain along the first direction. The lengths are differentiable and do not vanish, and
`L₁` does change. -/
def HasPoissonRatio (L₁ L₂ : ℝ → ℝ) (θ ν : ℝ) : Prop :=
  ∃ d₁ d₂, HasDerivAt L₁ d₁ θ ∧ HasDerivAt L₂ d₂ θ ∧ d₁ ≠ 0 ∧ L₁ θ ≠ 0 ∧ L₂ θ ≠ 0 ∧
    ν = -(d₂ / L₂ θ) / (d₁ / L₁ θ)

/-- The ratio of Poisson of a state is unique. -/
theorem HasPoissonRatio.unique {L₁ L₂ : ℝ → ℝ} {θ ν ν' : ℝ} (h : HasPoissonRatio L₁ L₂ θ ν)
    (h' : HasPoissonRatio L₁ L₂ θ ν') : ν = ν' := by
  obtain ⟨d₁, d₂, h1, h2, -, -, -, rfl⟩ := h
  obtain ⟨e₁, e₂, k1, k2, -, -, -, rfl⟩ := h'
  rw [h1.unique k1, h2.unique k2]

end PhysicsMath.Elasticity.FoldedStructures
