module

public import PhysicsMath.ClassicalMechanics.Lagrangian.Postulates
public import PhysicsMath.Relativity.General.Basic

/-!
# Postulate of general relativity: free fall

General relativity describes gravity by a metric `g` of spacetime. How bodies and light move in it
is assumed here. How matter determines the metric follows from the principle of stationary action
for gravity (`Action/Postulates.lean`): Einstein's equation, `SatisfiesEinsteinEquation`, is a
definition in `EinsteinEquation.lean` and a theorem in `Action/StationaryAction.lean`.

## Physical assumptions
- **Free fall** (the equivalence principle), `IsFreeFall`: the worldline of a freely falling body
  makes the action of `½ g_μν u^μ u^ν` stationary. The same law holds for all bodies: neither the
  mass nor the composition of the body appears. It is stated on an open set `s` of parameter values,
  `IsFreeFallOn`, because many worldlines cannot be described for all parameter values: they start
  at a singularity or leave the chart. `IsFreeFall` is the case `s = univ`.

## Inputs
The metric describes the system.

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §87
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

end PhysicsMath.Relativity.General
