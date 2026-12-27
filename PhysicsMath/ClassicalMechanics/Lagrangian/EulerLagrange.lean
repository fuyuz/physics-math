module

public import PhysicsMath.ClassicalMechanics.Lagrangian.Basic

/-!
# The Euler–Lagrange equation

Defines what it means for a path to solve `d/dt (∂L/∂v) = ∂L/∂x`. This is a definition, not a
postulate: the equation has to be derived from the principle of stationary action.

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §2
-/

@[expose] public section

namespace PhysicsMath.ClassicalMechanics.Lagrangian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The path `x` solves the **Euler–Lagrange equation** `d/dt (∂L/∂v) = ∂L/∂x` of `L`. -/
structure SolvesEulerLagrange (L : Lagrangian E) (x : ℝ → E) : Prop where
  contDiff : ContDiff ℝ 2 x
  equation : ∀ t, HasDerivAt (fun s => L.momentum s (x s) (deriv x s))
    (L.force t (x t) (deriv x t)) t

end PhysicsMath.ClassicalMechanics.Lagrangian
