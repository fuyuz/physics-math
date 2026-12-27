module

public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Point particle in a conservative force field

Defines a point particle in a real inner product space `E` (e.g. `EuclideanSpace ℝ (Fin 3)`)
and the conservative force acting on it.

The potential is defined on an open `domain` of positions, so that it may have singularities, such
as `-k/‖x‖` at the origin. `potential` is a total function, but its values outside `domain` have no
meaning.

## Physical assumptions
- The mass is a positive constant.
- The force is `F = -∇V` for a time-independent potential `V`, differentiable on the
  domain.

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §5
-/

@[expose] public section

open scoped Gradient

namespace PhysicsMath.ClassicalMechanics.Newtonian

/-- A point particle of mass `m` in a potential `V`. -/
structure ConservativeSystem (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- The mass `m`. -/
  mass : ℝ
  mass_pos : 0 < mass
  /-- The potential energy `V(x)`. -/
  potential : E → ℝ
  /-- The positions at which the potential is defined. -/
  domain : Set E
  isOpen_domain : IsOpen domain
  differentiableOn_potential : DifferentiableOn ℝ potential domain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A particle in a potential that is differentiable everywhere. -/
def ConservativeSystem.ofDifferentiable (m : ℝ) (hm : 0 < m) (V : E → ℝ)
    (hV : Differentiable ℝ V) : ConservativeSystem E where
  mass := m
  mass_pos := hm
  potential := V
  domain := Set.univ
  isOpen_domain := isOpen_univ
  differentiableOn_potential := hV.differentiableOn

/-- The potential is differentiable at every position in the domain. -/
theorem ConservativeSystem.differentiableAt_potential (S : ConservativeSystem E) {x : E}
    (hx : x ∈ S.domain) : DifferentiableAt ℝ S.potential x :=
  S.differentiableOn_potential.differentiableAt (S.isOpen_domain.mem_nhds hx)

variable [CompleteSpace E]

/-- The force `F(x) = -∇V(x)` on the particle at position `x`. -/
noncomputable def ConservativeSystem.force (S : ConservativeSystem E) (x : E) : E :=
  -∇ S.potential x

end PhysicsMath.ClassicalMechanics.Newtonian
