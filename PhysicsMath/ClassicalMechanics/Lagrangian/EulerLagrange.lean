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

/-- The path `x` stays in the domain of `L` and solves the **Euler–Lagrange equation**
`d/dt (∂L/∂v) = ∂L/∂x`. -/
structure SolvesEulerLagrange (L : Lagrangian E) (x : ℝ → E) : Prop where
  contDiff : ContDiff ℝ 2 x
  /-- At every time the state of the path is one that `L` describes. -/
  mem_domain : ∀ t, (t, x t, deriv x t) ∈ L.domain
  equation : ∀ t, HasDerivAt (fun s => L.momentum s (x s) (deriv x s))
    (L.force t (x t) (deriv x t)) t

end PhysicsMath.ClassicalMechanics.Lagrangian
