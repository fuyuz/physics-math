module

public import PhysicsMath.Relativity.General.Action.Basic

/-!
# Postulate: stationary action for gravity with matter

The metric realized in nature makes the total action `S_g[g] + S_m[g]` stationary under variations
of compact support, where `S_g = -(1/2κ) ∫ (R + 2Λ) √|det g| d⁴x`.

This is the only physical assumption of this directory. `Action/StationaryAction.lean` shows that it
is equivalent to Einstein's equation, which `General/Postulates.lean` states as a postulate:
with this file, that postulate is a theorem.

## Inputs that are not derived
The form of the gravitational action (that it is the integral of `R + 2Λ`), the constants `κ` and `Λ`
and the matter action `S_m` are inputs. Lovelock's theorem, which characterizes the action, is not
covered. The equations of motion of the matter fields are not assumed.

## Physical assumptions
- The principle of stationary action, `IsStationaryAction`.

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §93–§95
-/

@[expose] public section

open PhysicsMath.Mathematics.PseudoRiemannian

namespace PhysicsMath.Relativity.General

variable {n : ℕ}

/-- **Principle of stationary action** for gravity with matter: the metric `g` makes the total action
stationary. That is, for every smooth symmetric variation `h` with compact support inside the chart,
the derivative of `ε ↦ (S_g[g + ε h] - S_g[g]) + (S_m[g + ε h] - S_m[g])` at `ε = 0` is zero. -/
def IsStationaryAction (g : ChartMetric n) (cosmologicalConstant coupling : ℝ)
    (matter : MatterActionChange g) : Prop :=
  ∀ h : g.Variation,
    HasDerivAt (fun ε => gravitationalActionChange g cosmologicalConstant coupling h ε + matter h ε)
      0 0

end PhysicsMath.Relativity.General
