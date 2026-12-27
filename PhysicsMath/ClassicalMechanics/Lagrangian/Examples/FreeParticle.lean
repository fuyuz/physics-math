module

public import PhysicsMath.ClassicalMechanics.Lagrangian.Newton
public import PhysicsMath.ClassicalMechanics.Newtonian.Examples.FreeParticle

/-!
# Example: the free particle makes the action stationary

Uniform motion of a force-free particle makes the action of `L = m‖v‖²/2` stationary. This shows
that the principle of stationary action, `IsStationary`, can be satisfied.

## Main results
- `isStationary_freeMotion`: uniform motion is stationary

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §3, §4
-/

@[expose] public section

namespace PhysicsMath.ClassicalMechanics.Lagrangian

open Newtonian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Uniform motion `x(t) = x₀ + t v₀` makes the action of the free particle stationary. -/
theorem isStationary_freeMotion (m : ℝ) (hm : 0 < m) (x₀ v₀ : E) :
    IsStationary (natural (freeParticle E m hm) contDiffOn_const) fun t => x₀ + t • v₀ :=
  isStationary_position contDiffOn_const (freeMotion m hm x₀ v₀)

end PhysicsMath.ClassicalMechanics.Lagrangian
