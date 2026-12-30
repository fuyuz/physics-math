module

public import PhysicsMath.Relativity.General.Electromagnetism.Field

/-!
# Postulate: stationary action for the electromagnetic potential in curved spacetime

The potential `A_a` realized in nature makes the action `S[A] = ∫ √|det g| (-¼ F_ab F^ab) dⁿx` of
the field `F_ab = ∂_a A_b - ∂_b A_a` in the metric `g` stationary under variations of compact
support. It is the same principle, for the same total action, that `IsStationaryAction`
(`General/Action/Postulates.lean`) states for the metric; the action of gravity does not depend on
the potential. In flat spacetime it is `Electromagnetism/Maxwell/Postulates.lean` without charges.

`Electromagnetism/StationaryAction.lean` shows that it is equivalent to Maxwell's equations.

## Inputs that are not derived
The Lagrangian density `-¼ F_ab F^ab`, `electromagneticLagrangian`.

## Physical assumptions
- The principle of stationary action, `IsStationaryPotential`.

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §30, §90
-/

@[expose] public section

open scoped Matrix ContDiff Topology
open MeasureTheory PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian

namespace PhysicsMath.Relativity.General

variable {n : ℕ}

/-- The field `F_ab = ∂_a A_b - ∂_b A_a` of the potential `A`. -/
noncomputable def potentialField (A : (Fin n → ℝ) → Fin n → ℝ) (y : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b => partialDeriv a (fun z => A z b) y - partialDeriv b (fun z => A z a) y

/-- **Principle of stationary action** for the electromagnetic potential in the metric `g`: for
every smooth variation `a` with compact support inside the chart, the derivative of
`ε ↦ ∫ √|det g| (ℒ(A + ε a) - ℒ(A))` at `ε = 0` is zero. The potential is smooth on the chart,
which also makes the integrals meaningful. -/
structure IsStationaryPotential (g : ChartMetric n) (A : (Fin n → ℝ) → Fin n → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ A g.domain
  stationary : ∀ a : (Fin n → ℝ) → Fin n → ℝ, ContDiff ℝ ∞ a → HasCompactSupport a →
    tsupport a ⊆ g.domain →
    HasDerivAt (fun ε : ℝ => ∫ x, g.volumeDensity x
      * (electromagneticLagrangian g (potentialField (fun y => A y + ε • a y)) x
        - electromagneticLagrangian g (potentialField A) x)) 0 0

end PhysicsMath.Relativity.General
