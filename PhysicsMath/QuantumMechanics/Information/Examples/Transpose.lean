module

public import PhysicsMath.QuantumMechanics.Channels.Examples.Transpose
public import PhysicsMath.QuantumMechanics.Information.MutualInformation

/-!
# The transpose is not covered

The transpose of a qubit is positive and keeps the trace, but it is not completely positive. It is
not a physical operation, so the data processing inequality of `DataProcessing` and the bound on the
mutual information of `MutualInformation` do not apply to it. For the mutual information there is
nothing to state: the transpose of one half of a Bell pair is not a state at all.

This is a limitation of the hypothesis, not a counterexample to the inequality: the relative entropy
does not increase under any positive trace-preserving map (A. Müller-Hermes, D. Reeb, Ann. Henri
Poincaré **18**, 1777 (2017)), which is not proved in this project.

## Main results
- `not_isChannel_transpose`: the transpose is not a channel
- `not_isPositive_ampl_transpose_bell`: `(T ⊗ id)` of the Bell state is not a state

## References
- A. Peres, *Separability Criterion for Density Matrices*, Phys. Rev. Lett. **77**, 1413 (1996)
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct ComplexOrder

namespace PhysicsMath.QuantumMechanics.Information

open Foundations Foundations.SpinHalf Composite MixedStates MixedStates.DensityOperator Channels

/-- **The transpose of a qubit is not a channel**, so the theorems about channels do not apply to
it, although it maps states to states. -/
theorem not_isChannel_transpose :
    ¬ IsChannel (transposeMap (EuclideanSpace.basisFun (Fin 2) ℂ)) := fun h =>
  not_isPositive_partialTranspose_bell
    (h.completelyPositive.isPositiveMap_ampl _ (ofState bell).isPositive)

/-- Applied to one half of a Bell pair, the transpose gives no density operator, so the mutual
information of the result is not defined. -/
theorem not_isPositive_ampl_transpose_bell :
    ¬ ∃ τ : DensityOperator (Spinor ⊗[ℂ] Spinor),
      τ.op = ampl Spinor (transposeMap (EuclideanSpace.basisFun (Fin 2) ℂ)) (ofState bell).op :=
  fun ⟨τ, h⟩ => not_isPositive_partialTranspose_bell (h ▸ τ.isPositive)

end PhysicsMath.QuantumMechanics.Information
