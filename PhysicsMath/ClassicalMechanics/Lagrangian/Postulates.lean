module

public import PhysicsMath.ClassicalMechanics.Lagrangian.Basic

/-!
# Postulate: the principle of stationary action

This is the only physical postulate of Lagrangian mechanics: the paths realized in nature make the
action stationary under variations that vanish at the end points.

## Physical assumptions
- The principle of stationary action, stated as `IsStationary`.

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §2
-/

@[expose] public section

open scoped ContDiff

namespace PhysicsMath.ClassicalMechanics.Lagrangian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Principle of stationary action**: the path `x` makes the action of `L` stationary. That is,
on every time interval `[a, b]` and for every smooth variation `η` vanishing at `a` and `b`, the
derivative of `ε ↦ S[x + ε η]` at `ε = 0` is zero. -/
structure IsStationary (L : Lagrangian E) (x : ℝ → E) : Prop where
  contDiff : ContDiff ℝ 2 x
  stationary : ∀ a b : ℝ, a < b → ∀ η : ℝ → E, ContDiff ℝ ∞ η → η a = 0 → η b = 0 →
    HasDerivAt (fun ε : ℝ => L.action a b fun t => x t + ε • η t) 0 0

end PhysicsMath.ClassicalMechanics.Lagrangian
