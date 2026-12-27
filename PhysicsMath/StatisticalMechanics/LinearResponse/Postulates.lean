module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PhysicsMath.QuantumMechanics.Foundations.Basic

/-!
# Postulate: the von Neumann equation with a time-dependent Hamiltonian

## Physical assumptions
The state of a driven quantum system is a density operator `ρ t` that obeys
`iħ dρ/dt = [H t, ρ t]`, where the Hamiltonian `H t` depends continuously on the time.

The postulates of `QuantumMechanics/Foundations` only cover time-independent Hamiltonians, so this
does not follow from them. For a constant Hamiltonian it is a theorem there
(`MixedStates.vonNeumann_mix`); `Evolution.lean` proves that the two agree, and that the equation
has a unique solution for every initial operator.

A driven system is isolated apart from the given force: there is no heat bath during the evolution.

## Not covered
Infinite-dimensional spaces with unbounded Hamiltonians, open systems.

## References
- J. J. Sakurai, *Modern Quantum Mechanics*, §2.1, §3.4
-/

@[expose] public section

namespace PhysicsMath.StatisticalMechanics.LinearResponse

open PhysicsMath.QuantumMechanics.Foundations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Von Neumann equation** `iħ dρ/dt = [H t, ρ t]` for the operator `ρ t` and the
time-dependent Hamiltonian `Ham t`. That `ρ t` stays a density operator is not assumed; it
follows. -/
structure IsVonNeumannEvolution (ħ : ℝ) (Ham : ℝ → Observable H) (ρ : ℝ → H →L[ℂ] H) :
    Prop where
  /-- The reduced Planck constant is positive. -/
  hbar_pos : 0 < ħ
  /-- The Hamiltonian depends continuously on the time. -/
  continuous_ham : Continuous fun t => (Ham t : H →L[ℂ] H)
  /-- The state is differentiable in time. -/
  differentiable : Differentiable ℝ ρ
  /-- The von Neumann equation. -/
  vonNeumann : ∀ t, (Complex.I * ħ) • deriv ρ t = ⁅(Ham t : H →L[ℂ] H), ρ t⁆

end PhysicsMath.StatisticalMechanics.LinearResponse
