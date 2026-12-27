module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PhysicsMath.QuantumMechanics.Foundations.Measurement

/-!
# Postulates of quantum mechanics

## What is assumed, and what is only defined
The kinematic vocabulary (states as unit vectors, observables as self-adjoint operators,
expectation values, variances, projective measurements) is introduced by definitions in `Basic` and
`Measurement`. A definition cannot be true or false of nature; it becomes physics only when a law
relates it to something that is observed or that happens. Two laws do that here:

* the **Born rule** relates the formalism to the observed outcome probabilities of a measurement;
* the **Schrödinger equation** says how the state vector changes in time.

The choice of a complex Hilbert space `H` as the space of states is also a physical assumption. It
is made by the types: every statement of this theory is about such an `H`.

## Physical assumptions
- The Born rule, stated as `IsBornDistribution`.
- Time evolution by the Schrödinger equation `iħ dψ/dt = H ψ`, stated as
  `IsSchrodingerEvolution`, with a time-independent Hamiltonian `H` and `ħ > 0`.

## Not covered yet
- Identical particles.
- The state after a measurement (projection postulate).

Composite systems are treated in `QuantumMechanics/Composite`, mixed states in
`QuantumMechanics/MixedStates`, both for finite-dimensional spaces. Unbounded observables and
measurements with countably many outcomes are treated in `QuantumMechanics/Unbounded`, measurements
with a continuum of outcomes, in particular of position and momentum, in
`QuantumMechanics/Spectral`, and time-dependent Hamiltonians in
`StatisticalMechanics/LinearResponse`.

## References
- J. von Neumann, *Mathematical Foundations of Quantum Mechanics*, Ch. III
- J. J. Sakurai, *Modern Quantum Mechanics*, §1.4, §2.1
-/

@[expose] public section

namespace PhysicsMath.QuantumMechanics.Foundations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι]

/-- **Born rule**: `p i` is the probability of the outcome `i` when the projective measurement `M`
is performed on the state `ψ` exactly if `p i = ‖P i ψ‖²`. -/
structure IsBornDistribution (M : ProjectiveMeasurement H ι) (ψ : State H) (p : ι → ℝ) :
    Prop where
  /-- The probability of each outcome is the squared norm of the projected state vector. -/
  born : ∀ i, p i = ‖M.proj i ψ.vec‖ ^ 2

/-- **Schrödinger equation**: the state vector `ψ t` evolves with the Hamiltonian `Ham`, that is,
`iħ dψ/dt = Ham ψ` at every time. That `ψ t` stays normalized is not assumed; it follows. -/
structure IsSchrodingerEvolution (ħ : ℝ) (Ham : Observable H) (ψ : ℝ → H) : Prop where
  /-- The reduced Planck constant is positive. -/
  hbar_pos : 0 < ħ
  /-- The state vector is differentiable in time. -/
  differentiable : Differentiable ℝ ψ
  /-- The Schrödinger equation. -/
  schrodinger : ∀ t, (Complex.I * ħ) • deriv ψ t = (Ham : H →L[ℂ] H) (ψ t)

end PhysicsMath.QuantumMechanics.Foundations
