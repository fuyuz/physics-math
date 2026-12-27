module

public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Point particle in a conservative force field

Defines a point particle in a real inner product space `E` (e.g. `EuclideanSpace ℝ (Fin 3)`)
and the conservative force acting on it.

## Physical assumptions
- The mass is a positive constant.
- The force is `F = -∇V` for a time-independent potential `V`.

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
  differentiable_potential : Differentiable ℝ potential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The force `F(x) = -∇V(x)` on the particle at position `x`. -/
noncomputable def ConservativeSystem.force (S : ConservativeSystem E) (x : E) : E :=
  -∇ S.potential x

end PhysicsMath.ClassicalMechanics.Newtonian
