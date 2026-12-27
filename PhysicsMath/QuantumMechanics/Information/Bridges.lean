module

public import PhysicsMath.QuantumMechanics.Channels.Dilation
public import PhysicsMath.QuantumMechanics.Channels.Measurement
public import PhysicsMath.QuantumMechanics.Entropy.StrongSubadditivity

/-!
# The theories of channels and of entropy describe the same objects

`Channels` and `Entropy` were developed separately and define a few notions twice. This file proves
that the definitions agree, so that theorems of one theory can be applied in the other.

No physical assumption is made here.

## Main results
- `tmul_eq_tprod`: the product state `ρ.tmul σ` of `Channels` is `tprod ρ σ` of `Entropy`
- `conjUnitary_eq_unitaryTransform`: `ρ.conjUnitary U` is `unitaryTransform U ρ`
- `dephasing_op_eq_ignoreOutcome`, `apply_dephasing_eq_ignoreOutcome`: the channel `dephasing M`
  gives the state `ignoreOutcome M ρ`

## References
- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, §2.4, §8.2
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct ComplexOrder

namespace PhysicsMath.QuantumMechanics.Information

open Foundations Composite MixedStates MixedStates.DensityOperator Channels Entropy

variable {H E : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]
variable {ι : Type*} [Fintype ι]

omit [CompleteSpace H] [CompleteSpace E] in
/-- The two definitions of the product state `ρ ⊗ σ` agree. -/
theorem tmul_eq_tprod (ρ : DensityOperator H) (σ : DensityOperator E) :
    ρ.tmul σ = tprod ρ σ :=
  DensityOperator.ext (tprod_op ρ σ).symm

/-- The two definitions of the unitary evolution `U ρ U†` agree. Here `U` is a unitary operator, and
`Unitary.linearIsometryEquiv U` is the same map as a linear isometry. -/
theorem conjUnitary_eq_unitaryTransform (ρ : DensityOperator H) (U : unitary (Op H)) :
    ρ.conjUnitary U = unitaryTransform (Unitary.linearIsometryEquiv U) ρ := by
  refine DensityOperator.ext (ContinuousLinearMap.ext fun v => ?_)
  rw [unitaryTransform_apply]
  rfl

omit [FiniteDimensional ℂ H] in
/-- The channel `dephasing M` and the state `ignoreOutcome M ρ` of a projective measurement whose
outcome is ignored agree. -/
theorem dephasing_op_eq_ignoreOutcome (M : ProjectiveMeasurement H ι) (ρ : DensityOperator H) :
    dephasing M ρ.op = (ignoreOutcome M ρ).op :=
  dephasing_apply M ρ.op

/-- The same, for the map of density operators given by the channel. -/
theorem apply_dephasing_eq_ignoreOutcome (M : ProjectiveMeasurement H ι) (ρ : DensityOperator H) :
    (isChannel_dephasing M).apply ρ = ignoreOutcome M ρ :=
  DensityOperator.ext (dephasing_op_eq_ignoreOutcome M ρ)

end PhysicsMath.QuantumMechanics.Information
