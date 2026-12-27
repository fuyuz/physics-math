module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PhysicsMath.Electromagnetism.Maxwell.Basic

/-!
# Postulate: stationary action for the electromagnetic field

The only physical postulate of this theory: the potential realized in nature makes the action
`S[A] = ∫ ℒ d⁴x` stationary under variations of compact support.

The integral of `ℒ` over all of spacetime need not converge, so the principle is stated through the
change of the action, `∫ (ℒ(A + ε a) - ℒ(A)) d⁴x`, whose integrand vanishes outside the support
of the variation `a`.

## Inputs that are not derived
The Lagrangian density `ℒ = -¼ F_μν F^μν - J^μ A_μ` describes the system; this theory takes it
as an input. Its free part is derived in `Electromagnetism/GaugeSymmetry/`: gauge symmetry,
restricted Lorentz symmetry and the superposition principle determine it up to a factor and a total
derivative, and `GaugeSymmetry/StationaryAction.lean` derives the vacuum equations from these.
The coupling `J^μ A_μ` remains an input; `Coupling.lean` shows that its action is gauge invariant
exactly for a conserved current. The current `J` is an external source; the motion of the charges
that carry it is not described.

## Physical assumptions
- The principle of stationary action for `lagrangianDensity`, stated as `IsStationary`.

## Main definitions
- `IsStationary J A`: the potential `A` makes the action with source `J` stationary

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §27–§30
-/

@[expose] public section

open MeasureTheory PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open scoped ContDiff

namespace PhysicsMath.Electromagnetism.Maxwell

/-- **Principle of stationary action**: the potential `A` makes the action with external current
`J` stationary. That is, for every smooth compactly supported variation `a`, the derivative of
`ε ↦ ∫ (ℒ(A + ε a) - ℒ(A)) d⁴x` at `ε = 0` is zero.

The regularity assumptions are that `A` is twice continuously differentiable and `J` is
continuous. They also make the integrals meaningful: the Lean integral of a non-integrable
function is zero. -/
structure IsStationary (J : Current) (A : Potential) : Prop where
  contDiff : ContDiff ℝ 2 A
  continuous_current : Continuous J
  stationary : ∀ a : Potential, ContDiff ℝ ∞ a → HasCompactSupport a →
    HasDerivAt (fun ε : ℝ => ∫ x, (lagrangianDensity (A + ε • a) J x - lagrangianDensity A J x))
      0 0

end PhysicsMath.Electromagnetism.Maxwell
