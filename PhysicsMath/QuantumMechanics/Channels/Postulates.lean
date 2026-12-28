module

public import PhysicsMath.QuantumMechanics.Channels.Basic

/-!
# The postulates of physical operations

A physical operation is anything that can be done to a system: waiting, coupling it to other
systems, measuring and forgetting the outcome. It turns a state `ρ` of the input system into a state
`f ρ` of the output system. Nothing about its form is assumed, in particular not that it is linear
in `ρ`, and no law of motion is used.

## Physical assumptions
- An operation maps density operators to density operators. This is made by the type
  `DensityOperator H → DensityOperator K`: it is deterministic, every input gives an output.
- **The operation can be applied to a part** (`IsPhysicalOperation.extends_to_composite`): for
  every finite-dimensional system `E` next to it, doing the operation on the first part and nothing
  to `E` is again an operation on the composite system. So it maps all states, including entangled
  ones, to states, and it **respects mixtures** (`RespectsMixtures`): if the input `ρ k` is
  prepared with probability `w k`, the output is the one of `ρ k` with probability `w k`. On
  product states it gives `f ρ ⊗ σ`.

That `f` itself respects mixtures follows (`IsPhysicalOperation.respectsMixtures` in `Linearity`).
The assumption is complete positivity in its physical form; that it amounts to `Φ ⊗ id` being
positive for the linear map `Φ` of `f` is proved in `Kraus`. It does not follow from the respect
for mixtures of `f` alone (see `Examples.Transpose`). The assumption can be satisfied: see
`isPhysicalOperation_id` and `IsChannel.isPhysicalOperation` in `Kraus`.

## Not covered
- Infinite-dimensional systems.
- Operations that succeed only with some probability (trace-decreasing maps).
- Continuous families of operations in time, in particular the Lindblad equation.
- Operations on a system that is initially correlated with its environment: the output is then not
  a function of the reduced input state.

## References
- K. Kraus, *States, Effects, and Operations*, Lecture Notes in Physics 190 (1983)
- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, §8.2.4
-/

@[expose] public section

open scoped TensorProduct

namespace PhysicsMath.QuantumMechanics.Channels

open MixedStates MixedStates.DensityOperator

variable {H K : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  [CompleteSpace K]

/-- **A mixture of inputs gives the same mixture of the outputs**: `f (∑ wₖ ρₖ) = ∑ wₖ f (ρₖ)` for
all probabilities `wₖ`. -/
def RespectsMixtures (f : DensityOperator H → DensityOperator K) : Prop :=
  ∀ (n : ℕ) (w : Fin n → ℝ) (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1)
    (ρ : Fin n → DensityOperator H),
    f (mix w hw hsum ρ) = mix w hw hsum fun k => f (ρ k)

/-- **A physical operation** from the system `H` to the system `K`. -/
structure IsPhysicalOperation (f : DensityOperator H → DensityOperator K) : Prop where
  /-- The operation can be performed on one part of a larger system, leaving the other part, an
  arbitrary `n`-dimensional system, alone; this respects mixtures. -/
  extends_to_composite : ∀ n : ℕ,
    ∃ g : DensityOperator (H ⊗[ℂ] Anc n) → DensityOperator (K ⊗[ℂ] Anc n),
      RespectsMixtures g ∧ ∀ (ρ : DensityOperator H) (σ : DensityOperator (Anc n)),
        g (ρ.tmul σ) = (f ρ).tmul σ

end PhysicsMath.QuantumMechanics.Channels
