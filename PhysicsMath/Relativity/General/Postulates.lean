module

public import PhysicsMath.ClassicalMechanics.Lagrangian.Postulates
public import PhysicsMath.Relativity.General.Basic

/-!
# Postulates of general relativity

General relativity describes gravity by a metric `g` of spacetime. Two physical laws are assumed.

## Physical assumptions
- **Free fall** (the equivalence principle), `IsFreeFall`: the worldline of a freely falling body
  makes the action of `½ g_μν u^μ u^ν` stationary. The same law holds for all bodies: neither the
  mass nor the composition of the body appears. It is stated on an open set `s` of parameter values,
  `IsFreeFallOn`, because many worldlines cannot be described for all parameter values: they start
  at a singularity or leave the chart. `IsFreeFall` is the case `s = univ`.
- **Einstein's equation**, `SatisfiesEinsteinEquation`: `G_μν - Λ g_μν = κ T_μν`.

Einstein's equation is assumed here and not yet derived from an action. It is a candidate for
"derive, then demote": stationarity of the Einstein–Hilbert action would replace it.

## Inputs
The metric, the stress-energy tensor `T`, the cosmological constant `Λ` and the coupling `κ`
describe the system. `NewtonianLimit.lean` shows that `κ = 8 π G / c⁴`.

## Sign convention
`R^a_{bcd}` and `R_bd = R^a_{bad}` as in `Mathematics/PseudoRiemannian/Curvature.lean`, with the
signature `(+,-,-,-)`. With this signature the cosmological term is `-Λ g_μν` on the left-hand side,
as in Landau and Lifshitz, and `Λ > 0` is de Sitter space (`Examples/DeSitter.lean`).

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §87, §95
-/

@[expose] public section

open scoped Matrix
open PhysicsMath.ClassicalMechanics.Lagrangian PhysicsMath.Mathematics.PseudoRiemannian

namespace PhysicsMath.Relativity.General

variable {n : ℕ}

/-- **Free fall** (equivalence principle) on an open set `s` of parameter values: during `s` the
worldline `x` of a freely falling body is in the chart and makes the action of `½ g_μν u^μ u^ν`
stationary. `isFreeFallOn_iff_isGeodesicOn` turns this into the geodesic equation. -/
def IsFreeFallOn (g : ChartMetric n) (s : Set ℝ) (x : ℝ → Fin n → ℝ) : Prop :=
  IsStationaryOn (freeFallLagrangian g) s x

/-- **Free fall** (equivalence principle) of a worldline that is defined for all parameter values:
`x` makes the action of `½ g_μν u^μ u^ν` stationary.

That the velocity is timelike (bodies) or null (light) is not part of this predicate.
`IsGeodesic.metric_velocity_eq` shows that `g_μν u^μ u^ν` is constant along the worldline, so this
property is preserved. -/
def IsFreeFall (g : ChartMetric n) (x : ℝ → Fin n → ℝ) : Prop :=
  IsStationary (freeFallLagrangian g) x

/-- `IsFreeFall` is free fall on all parameter values. -/
theorem isFreeFall_iff_isFreeFallOn_univ {g : ChartMetric n} {x : ℝ → Fin n → ℝ} :
    IsFreeFall g x ↔ IsFreeFallOn g Set.univ x :=
  isStationary_iff_isStationaryOn_univ

/-- **Einstein's equation** `G_μν - Λ g_μν = κ T_μν` at every point of the chart, for the
stress-energy tensor `T_μν`.

This sign of the cosmological constant `Λ` belongs to the signature `(+,-,-,-)`: moving the term to
the right-hand side, `Λ > 0` corresponds to a positive vacuum energy density. -/
def SatisfiesEinsteinEquation (g : ChartMetric n) (cosmologicalConstant coupling : ℝ)
    (T : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x ∈ g.domain, g.einstein x - cosmologicalConstant • g.toFun x = coupling • T x

end PhysicsMath.Relativity.General
