module

public import PhysicsMath.QuantumMechanics.Composite.Basic
public import PhysicsMath.QuantumMechanics.Foundations.Postulates

/-!
# The composition postulate

## What is assumed, and what is only defined
The tensor product `H₁ ⊗[ℂ] H₂`, its inner product, product states and the operators `A ⊗ 1` and
`1 ⊗ B` are definitions (see `Basic`). Two physical assumptions relate them to a system made of two
distinguishable parts:

* **State space.** The states of the composite system are the unit vectors of `H₁ ⊗[ℂ] H₂`. As for
  the Hilbert space of a single system, this assumption is made by the types: every statement about
  the composite system is about `State (H₁ ⊗[ℂ] H₂)`.
* **Local measurements.** Performing the measurement `M₁` on the first part together with `M₂` on
  the second part is, as a measurement on the composite system, the one with the projections
  `P i ⊗ Q j`. This is stated as `IsJointLocalMeasurement`.

The probabilities of the joint outcomes are then given by the Born rule `IsBornDistribution` of the
composite system; no further probability law is assumed. Measuring one part alone is the special
case in which the measurement on the other part has a single outcome with projection `1`.

That an observable `A` of the first part acts as `A ⊗ 1` is the same assumption read for
observables: see `IsJointLocalMeasurement.observable_fst`.

That every `IsJointLocalMeasurement` requirement can be met is shown by `jointMeasurement` in
`Measurement`.

## Physical assumptions
- The state space of a composite system is the tensor product.
- `IsJointLocalMeasurement`: local measurements act on their own tensor factor.

## Not covered
- Infinite-dimensional parts (see `Basic`).
- Identical particles: the parts are assumed distinguishable.

## References
- J. von Neumann, *Mathematical Foundations of Quantum Mechanics*, Ch. VI
- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, §2.2.8
-/

@[expose] public section

open scoped TensorProduct

namespace PhysicsMath.QuantumMechanics.Composite

open Foundations

variable {H₁ H₂ : Type*}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
  [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
  [CompleteSpace H₂]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Composition postulate for measurements**: `N` describes, on the composite system, performing
`M₁` on the first part and `M₂` on the second part exactly if the projection of the joint outcome
`(i, j)` is `P i ⊗ Q j`. -/
structure IsJointLocalMeasurement (M₁ : ProjectiveMeasurement H₁ ι)
    (M₂ : ProjectiveMeasurement H₂ κ) (N : ProjectiveMeasurement (H₁ ⊗[ℂ] H₂) (ι × κ)) :
    Prop where
  /-- Each local projection acts on its own tensor factor. -/
  proj_eq : ∀ i j, N.proj (i, j) = TensorProduct.mapL (M₁.proj i) (M₂.proj j)

end PhysicsMath.QuantumMechanics.Composite
