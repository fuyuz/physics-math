module

public import PhysicsMath.ClassicalMechanics.Lagrangian.Postulates
public import PhysicsMath.Relativity.General.Basic

/-!
# Postulates of general relativity

General relativity describes gravity by a metric `g` of spacetime. Two physical laws are assumed.

## Physical assumptions
- **Free fall** (the equivalence principle), `IsFreeFall`: the worldline of a freely falling body
  makes the action of `½ g_μν u^μ u^ν` stationary. The same law holds for all bodies: neither the
  mass nor the composition of the body appears.
- **Einstein's equation**, `SatisfiesEinsteinEquation`: `G_μν + Λ g_μν = κ T_μν`.

Einstein's equation is assumed here and not yet derived from an action. It is a candidate for
"derive, then demote": stationarity of the Einstein–Hilbert action would replace it.

## Inputs
The metric, the stress-energy tensor `T`, the cosmological constant `Λ` and the coupling `κ`
describe the system. `NewtonianLimit.lean` shows that `κ = 8 π G / c⁴`.

## Sign convention
`R^a_{bcd}` and `R_bd = R^a_{bad}` as in `Mathematics/PseudoRiemannian/Curvature.lean`, with the
signature `(+,-,-,-)`.

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §87, §95
-/

@[expose] public section

open scoped Matrix
open PhysicsMath.ClassicalMechanics.Lagrangian PhysicsMath.Mathematics.PseudoRiemannian

namespace PhysicsMath.Relativity.General

variable {n : ℕ}

/-- **Free fall** (equivalence principle): the worldline `x` of a freely falling body makes the
action of `½ g_μν u^μ u^ν` stationary. -/
def IsFreeFall (g : ChartMetric n) (x : ℝ → Fin n → ℝ) : Prop :=
  IsStationary (freeFallLagrangian g) x

/-- **Einstein's equation** `G_μν + Λ g_μν = κ T_μν` at every point of the chart, for the
stress-energy tensor `T_μν`. -/
def SatisfiesEinsteinEquation (g : ChartMetric n) (cosmologicalConstant coupling : ℝ)
    (T : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x ∈ g.domain, g.einstein x + cosmologicalConstant • g.toFun x = coupling • T x

end PhysicsMath.Relativity.General
