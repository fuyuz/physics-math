module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PhysicsMath.QuantumMechanics.Unbounded.Basic

/-!
# Postulates of quantum mechanics for unbounded observables

The two laws of `Foundations/Postulates.lean`, stated for the observables that occur in most
physical systems. They are not new physics: for a bounded Hamiltonian the Schrödinger equation
here is equivalent to `IsSchrodingerEvolution` (`Unbounded/Bounded.lean`), and for finitely many
outcomes the Born rule here is equivalent to `IsBornDistribution`.

## Physical assumptions
- The Born rule for a measurement with countably many outcomes, `IsDiscreteBornDistribution`.
- Time evolution by the Schrödinger equation `iħ dψ/dt = H ψ` with `ψ t` in the domain of the
  self-adjoint Hamiltonian `H`, `IsUnboundedSchrodingerEvolution`. `H` is independent of time and
  `ħ > 0`.

Measurements with a continuum of outcomes (position, momentum) are treated in
`QuantumMechanics/Spectral`. The Born rule there implies the one here for observables with a
complete orthonormal system of eigenvectors.

## References
- J. von Neumann, *Mathematical Foundations of Quantum Mechanics*, Ch. III
- M. Reed, B. Simon, *Methods of Modern Mathematical Physics* I, §VIII.4
-/

@[expose] public section

namespace PhysicsMath.QuantumMechanics.Unbounded

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*}

/-- A projective measurement with outcomes labelled by `ι`, possibly infinitely many: orthogonal
projections whose values on every vector add up to that vector. -/
structure DiscreteMeasurement (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ι : Type*) where
  /-- The projection onto the states for which the outcome `i` is certain. -/
  proj : ι → H →L[ℂ] H
  /-- Each `proj i` is an orthogonal projection. -/
  isStarProjection : ∀ i, IsStarProjection (proj i)
  /-- The outcomes are exhaustive. -/
  hasSum_proj : ∀ v : H, HasSum (fun i => proj i v) v

/-- **Born rule**: `p i` is the probability of the outcome `i` when the measurement `M` is performed
on the state `ψ` exactly if `p i = ‖P i ψ‖²`. -/
structure IsDiscreteBornDistribution (M : DiscreteMeasurement H ι) (ψ : Foundations.State H)
    (p : ι → ℝ) : Prop where
  /-- The probability of each outcome is the squared norm of the projected state vector. -/
  born : ∀ i, p i = ‖M.proj i ψ.vec‖ ^ 2

/-- **Schrödinger equation** with an unbounded Hamiltonian: at every time `ψ t` lies in the domain
of `Ham` and `iħ dψ/dt = Ham ψ`. -/
structure IsUnboundedSchrodingerEvolution (ħ : ℝ) (Ham : UnboundedObservable H) (ψ : ℝ → H) :
    Prop where
  /-- The reduced Planck constant is positive. -/
  hbar_pos : 0 < ħ
  /-- The state vector is in the domain of the Hamiltonian. -/
  mem_domain : ∀ t, ψ t ∈ Ham.1.domain
  /-- The state vector is differentiable in time. -/
  differentiable : Differentiable ℝ ψ
  /-- The Schrödinger equation. -/
  schrodinger : ∀ t, (Complex.I * ħ) • deriv ψ t = Ham.1 ⟨ψ t, mem_domain t⟩

end PhysicsMath.QuantumMechanics.Unbounded
