module

public import PhysicsMath.QuantumMechanics.Entropy.Relative
public import PhysicsMath.QuantumMechanics.MixedStates.PartialTrace

/-!
# Entropies under isometries

An isometry `W` (`W† W = 1`) maps the state `ρ` of a system to the state `W ρ W†` of a larger one.
Neither the entropy nor the relative entropy changes, because `log (W σ W†) = W (log σ) W†`.
Unitary transformations are the special case in which `W` is onto. No physical assumption is made
here.

## Restriction: finite dimensions
All Hilbert spaces are finite-dimensional.

## Main definitions
- `isometryTransform W hW ρ`: the state `W ρ W†` for an isometry `W`

## Main results
- `log_isometryTransform`: `log (W σ W†) = W (log σ) W†`
- `vonNeumannEntropy_isometryTransform`: `S(W ρ W†) = S(ρ)`
- `relativeEntropy_isometryTransform`: `D(W ρ W† ‖ W σ W†) = D(ρ ‖ σ)`
- `unitaryTransform_eq_isometryTransform`: unitary transformations are a special case

## References
- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, §11.3, §11.4
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder

namespace PhysicsMath.QuantumMechanics.Entropy

open Foundations MixedStates MixedStates.DensityOperator InnerProductSpace

variable {H K : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  [CompleteSpace K]

/-- The state `W ρ W†` of a system that is mapped into a larger one by the isometry `W`
(`W† W = 1`). -/
noncomputable def isometryTransform (W : H →L[ℂ] K) (hW : W.adjoint ∘L W = 1)
    (ρ : DensityOperator H) : DensityOperator K where
  op := W ∘L ρ.op ∘L W.adjoint
  isPositive := ρ.isPositive.conj_adjoint W
  tr_op := by
    have h := tr_adjoint_conj_mul W 1 ρ.op
    have h1 : W.adjoint ∘L (1 : K →L[ℂ] K) ∘L W = 1 := by
      rwa [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
    rw [h1, one_mul, one_mul, ρ.tr_op] at h
    exact h.symm

/-- The support condition is preserved by isometries. -/
theorem supportedOn_isometryTransform (W : H →L[ℂ] K) (hW : W.adjoint ∘L W = 1)
    {ρ σ : DensityOperator H} (h : SupportedOn ρ σ) :
    SupportedOn (isometryTransform W hW ρ) (isometryTransform W hW σ) := by
  intro v hv
  have h1 := congrArg W.adjoint hv
  rw [map_zero] at h1
  change W.adjoint (W (σ.op (W.adjoint v))) = 0 at h1
  rw [← ContinuousLinearMap.comp_apply, hW, one_apply_eq_self] at h1
  change W (ρ.op (W.adjoint v)) = 0
  rw [h _ h1, map_zero]

/-- `log (W σ W†) = W (log σ) W†` for an isometry `W`, also if `σ` does not have full rank, since
`log 0 = 0`. -/
theorem log_isometryTransform (W : H →L[ℂ] K) (hW : W.adjoint ∘L W = 1) (σ : DensityOperator H) :
    CFC.log (isometryTransform W hW σ).op = W ∘L CFC.log σ.op ∘L W.adjoint := by
  have hWW : ∀ x, W.adjoint (W x) = x := fun x => by
    rw [← ContinuousLinearMap.comp_apply, hW, one_apply_eq_self]
  have hsa := (isometryTransform W hW σ).isPositive.isSelfAdjoint
  -- on the range of `W`, in the eigenbasis of `σ`
  have hrange : CFC.log (isometryTransform W hW σ).op ∘L W = W ∘L CFC.log σ.op := by
    refine ContinuousLinearMap.coe_inj.mp (σ.eigenvectorBasis.toBasis.ext fun j => ?_)
    rw [σ.eigenvectorBasis.coe_toBasis]
    have h1 : (isometryTransform W hW σ).op (W (σ.eigenvectorBasis j))
        = (σ.eigenvalues j : ℂ) • W (σ.eigenvectorBasis j) := by
      change W (σ.op (W.adjoint (W (σ.eigenvectorBasis j)))) = _
      rw [hWW, σ.op_apply_eigenvectorBasis, map_smul]
    change CFC.log (isometryTransform W hW σ).op (W (σ.eigenvectorBasis j))
      = W (CFC.log σ.op (σ.eigenvectorBasis j))
    unfold CFC.log
    rw [cfc_apply_eigenvector hsa h1,
      cfc_apply_eigenvector σ.isPositive.isSelfAdjoint (σ.op_apply_eigenvectorBasis j), map_smul]
  refine ContinuousLinearMap.ext fun v => ?_
  -- and it vanishes on the orthogonal complement of the range
  have h0 : (isometryTransform W hW σ).op (v - W (W.adjoint v))
      = ((0 : ℝ) : ℂ) • (v - W (W.adjoint v)) := by
    change W (σ.op (W.adjoint (v - W (W.adjoint v)))) = _
    rw [map_sub W.adjoint, hWW, sub_self, map_zero, map_zero, Complex.ofReal_zero, zero_smul]
  have h1 := cfc_apply_eigenvector hsa h0 Real.log
  unfold CFC.log at hrange ⊢
  rw [Real.log_zero, Complex.ofReal_zero, zero_smul, map_sub, sub_eq_zero] at h1
  exact h1.trans (DFunLike.congr_fun hrange (W.adjoint v))

/-- `Tr (W ρ W† log (W σ W†)) = Tr (ρ log σ)` for an isometry `W`. -/
theorem tr_isometryTransform_mul_log (W : H →L[ℂ] K) (hW : W.adjoint ∘L W = 1)
    (ρ σ : DensityOperator H) :
    tr ((isometryTransform W hW ρ).op * CFC.log (isometryTransform W hW σ).op)
      = tr (ρ.op * CFC.log σ.op) := by
  have h : W.adjoint ∘L CFC.log (isometryTransform W hW σ).op ∘L W = CFC.log σ.op := by
    rw [log_isometryTransform]
    refine ContinuousLinearMap.ext fun x => ?_
    have hWW : ∀ x, W.adjoint (W x) = x := fun x => by
      rw [← ContinuousLinearMap.comp_apply, hW, one_apply_eq_self]
    simp only [ContinuousLinearMap.comp_apply, hWW]
  rw [← h]
  have h2 := tr_adjoint_conj_mul W (CFC.log (isometryTransform W hW σ).op) ρ.op
  rw [tr_mul_comm ρ.op, h2, tr_mul_comm]
  rfl

/-- **An isometry does not change the entropy.** -/
theorem vonNeumannEntropy_isometryTransform (W : H →L[ℂ] K) (hW : W.adjoint ∘L W = 1)
    (ρ : DensityOperator H) :
    vonNeumannEntropy (isometryTransform W hW ρ) = vonNeumannEntropy ρ := by
  rw [vonNeumannEntropy_eq_tr, vonNeumannEntropy_eq_tr, tr_isometryTransform_mul_log]

/-- **An isometry does not change the relative entropy**: `D(W ρ W† ‖ W σ W†) = D(ρ ‖ σ)`. -/
theorem relativeEntropy_isometryTransform (W : H →L[ℂ] K) (hW : W.adjoint ∘L W = 1)
    (ρ σ : DensityOperator H) :
    relativeEntropy (isometryTransform W hW ρ) (isometryTransform W hW σ)
      = relativeEntropy ρ σ := by
  rw [relativeEntropy, relativeEntropy, vonNeumannEntropy_isometryTransform,
    tr_isometryTransform_mul_log]

/-- A unitary transformation `U ρ U†` is the transformation by the isometry `U`. -/
theorem unitaryTransform_eq_isometryTransform (U : H ≃ₗᵢ[ℂ] K) (ρ : DensityOperator H) :
    unitaryTransform U ρ
      = isometryTransform (U.toContinuousLinearEquiv : H →L[ℂ] K)
          U.toLinearIsometry.adjoint_comp_self ρ := by
  refine DensityOperator.ext ?_
  change _ = _ ∘L ρ.op ∘L ContinuousLinearMap.adjoint (U.toContinuousLinearEquiv : H →L[ℂ] K)
  rw [LinearIsometryEquiv.adjoint_eq_symm]
  rfl

end PhysicsMath.QuantumMechanics.Entropy
