module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import PhysicsMath.Mathematics.Stone
public import PhysicsMath.QuantumMechanics.Unbounded.Basic

/-!
# The Born rule for an arbitrary self-adjoint observable

A measurement of an observable `A` gives a real number at random. Which probability distribution it
has in the state `ψ` is stated here without the spectral theorem: its characteristic function is
`∫ e^{itx} dP(x) = ⟪ψ, e^{itA} ψ⟫`, where `e^{itA}` is the group of Stone's theorem,
`G.U s = e^{-isA}`. That exactly one probability measure has this property, and that it is
`P(B) = ⟪ψ, E(B) ψ⟫` with the spectral measure `E` of `A`, is proved in `Spectral/BornRule.lean`.

This is the Born rule of `Foundations` and `Unbounded`, now also for observables with a continuous
spectrum; it reduces to them for the observables they cover.

## Physical assumptions
- The Born rule, `IsSpectralBornDistribution`.

## Not covered
Joint measurements of several commuting observables, the state after a measurement with a continuum
of outcomes, and generalized eigenvectors such as plane waves.

## References
- J. von Neumann, *Mathematical Foundations of Quantum Mechanics*, Ch. III
- M. Reed, B. Simon, *Methods of Modern Mathematical Physics* I, §VIII.3
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace PhysicsMath.QuantumMechanics.Spectral

open Mathematics Unbounded

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Born rule**: `P` is the probability distribution of the values found when the observable `A`
is measured in the state `ψ`. -/
structure IsSpectralBornDistribution (A : UnboundedObservable H) (ψ : Foundations.State H)
    (P : Measure ℝ) : Prop where
  /-- The outcomes have a probability distribution. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- The characteristic function of the distribution is `t ↦ ⟪ψ, e^{itA} ψ⟫`. -/
  born : ∀ G : UnitaryGroup H, G.generator = A.1 →
    ∀ t : ℝ, charFun P t = ⟪ψ.vec, G.U (-t) ψ.vec⟫_ℂ

end PhysicsMath.QuantumMechanics.Spectral
