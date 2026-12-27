module

public import PhysicsMath.QuantumMechanics.Information.DataProcessing

/-!
# Mutual information under local operations

A physical operation on one part of a composite system cannot create correlations with the other
part: the mutual information `I(A:B)` does not increase. The operation is `Φ ⊗ id`, that is,
`ampl E Φ` of `Channels/Basic`: `Φ` acts on the **first** factor `A` of `H ⊗ E`, and the second
factor `B = E` is left alone. The output of `Φ` may be a different system.

The mutual information is measured with the natural logarithm, in units of `k_B` (nats).

No physical assumption is added.

## Restriction: finite dimensions
All Hilbert spaces are finite-dimensional.

## Main results
- `isChannel_ampl`: `Φ ⊗ id` is a channel
- `reducedFst_apply_ampl`, `reducedSnd_apply_ampl`: the reduced states after the operation
- `mutualInformation_apply_ampl_le`: `I(A':B) ≤ I(A:B)`

## Not covered
The statement for an operation on the second factor, which follows by exchanging the factors, is not
formulated.

## References
- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, §11.4
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct ComplexOrder

namespace PhysicsMath.QuantumMechanics.Information

open Foundations Composite MixedStates MixedStates.DensityOperator Channels Entropy

variable {H K E : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  [CompleteSpace K]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

/-- **A channel applied to one part of a system is a channel**: `Φ ⊗ id` is completely positive
and keeps the trace. -/
theorem isChannel_ampl {Φ : SuperOp H K} (hΦ : IsChannel Φ) : IsChannel (ampl E Φ) where
  completelyPositive := by
    obtain ⟨n, V, -, rfl⟩ := (isChannel_iff_kraus Φ).mp hΦ
    rw [ampl_krausMap]
    exact isCompletelyPositive_krausMap _
  tracePreserving := hΦ.isTracePreserving_ampl

omit [CompleteSpace H] [CompleteSpace E] in
/-- `Tr (A ⊗ B) = Tr A · Tr B`. -/
theorem tr_mapL (A : Op H) (B : Op E) : tr (TensorProduct.mapL A B) = tr A * tr B := by
  have hm : (TensorProduct.mapL A B : H ⊗[ℂ] E →ₗ[ℂ] H ⊗[ℂ] E)
      = TensorProduct.map (A : H →ₗ[ℂ] H) (B : E →ₗ[ℂ] E) :=
    TensorProduct.ext' fun x y => by simp
  rw [tr, hm]
  exact LinearMap.trace_tensorProduct' _ _

omit [FiniteDimensional ℂ H] [CompleteSpace H] [FiniteDimensional ℂ E] [CompleteSpace E] in
/-- `(A ⊗ C) (1 ⊗ B) = A ⊗ C B`. -/
private theorem mapL_mul_lTensor (A : Op H) (C B : Op E) :
    TensorProduct.mapL A C * B.lTensor H = TensorProduct.mapL A (C * B) := by
  refine ContinuousLinearMap.coe_inj.mp (TensorProduct.ext' fun x y => ?_)
  simp

/-- The reduced state of the part that is acted on: `Tr_E ((Φ ⊗ id) ρ) = Φ (Tr_E ρ)`. -/
theorem reducedFst_apply_ampl {Φ : SuperOp H K} (hΦ : IsChannel Φ)
    (ρ : DensityOperator (H ⊗[ℂ] E)) :
    ((isChannel_ampl (E := E) hΦ).apply ρ).reducedFst = hΦ.apply ρ.reducedFst := by
  have h : partialTrace E ∘ₗ ampl E Φ = Φ ∘ₗ partialTrace E := by
    refine superOp_mapL_ext fun A B => ?_
    simp only [LinearMap.comp_apply, ampl_mapL]
    rw [partialTrace, partialTrace, krausMap_tmulRight_adjoint_mapL,
      krausMap_tmulRight_adjoint_mapL, map_smul]
  refine DensityOperator.ext ?_
  rw [← partialTrace_op]
  change (partialTrace E ∘ₗ ampl E Φ) ρ.op = Φ ρ.reducedFst.op
  rw [h, ← partialTrace_op, LinearMap.comp_apply]

/-- The reduced state of the part that is left alone does not change: this is no-signalling for a
local operation. -/
theorem reducedSnd_apply_ampl {Φ : SuperOp H K} (hΦ : IsChannel Φ)
    (ρ : DensityOperator (H ⊗[ℂ] E)) :
    ((isChannel_ampl (E := E) hΦ).apply ρ).reducedSnd = ρ.reducedSnd := by
  refine DensityOperator.ext (eq_of_tr_mul_eq fun B => ?_)
  rw [tr_reducedSnd_mul, tr_reducedSnd_mul]
  -- both sides are linear functionals of `ρ`, so it suffices to check `A ⊗ C`
  let tK : Op (K ⊗[ℂ] E) →ₗ[ℂ] ℂ :=
    LinearMap.trace ℂ (K ⊗[ℂ] E) ∘ₗ ContinuousLinearMap.coeLM ℂ
  let tH : Op (H ⊗[ℂ] E) →ₗ[ℂ] ℂ :=
    LinearMap.trace ℂ (H ⊗[ℂ] E) ∘ₗ ContinuousLinearMap.coeLM ℂ
  have h : tK ∘ₗ LinearMap.mulRight ℂ (B.lTensor K) ∘ₗ ampl E Φ
      = tH ∘ₗ LinearMap.mulRight ℂ (B.lTensor H) := by
    refine superOp_mapL_ext fun A C => ?_
    change tr (ampl E Φ (TensorProduct.mapL A C) * B.lTensor K)
      = tr (TensorProduct.mapL A C * B.lTensor H)
    rw [ampl_mapL, mapL_mul_lTensor, mapL_mul_lTensor, tr_mapL, tr_mapL, hΦ.tracePreserving]
  exact LinearMap.congr_fun h ρ.op

/-- A local operation maps a product state to the product state `Φ ρ ⊗ σ`. -/
theorem apply_ampl_tprod {Φ : SuperOp H K} (hΦ : IsChannel Φ) (ρ : DensityOperator H)
    (σ : DensityOperator E) :
    (isChannel_ampl (E := E) hΦ).apply (tprod ρ σ) = tprod (hΦ.apply ρ) σ := by
  refine DensityOperator.ext ?_
  change ampl E Φ (tprod ρ σ).op = (tprod (hΦ.apply ρ) σ).op
  rw [tprod_op, tprod_op, ampl_mapL]
  rfl

/-- **A channel on one part does not increase the mutual information**: `I(A':B) ≤ I(A:B)`, where
`Φ : A → A'` acts on the first factor of `H ⊗ E`. -/
theorem mutualInformation_apply_ampl_le {Φ : SuperOp H K} (hΦ : IsChannel Φ)
    (ρ : DensityOperator (H ⊗[ℂ] E)) :
    mutualInformation ((isChannel_ampl (E := E) hΦ).apply ρ) ≤ mutualInformation ρ := by
  rw [mutualInformation_eq_relativeEntropy, mutualInformation_eq_relativeEntropy ρ,
    reducedFst_apply_ampl hΦ, reducedSnd_apply_ampl hΦ, ← apply_ampl_tprod hΦ]
  exact relativeEntropy_channel_apply_le (isChannel_ampl hΦ) (supportedOn_tprod_reduced ρ)

end PhysicsMath.QuantumMechanics.Information
