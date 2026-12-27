module

public import PhysicsMath.QuantumMechanics.Entropy.Monotonicity

/-!
# Strong subadditivity

For three systems `A`, `B`, `C`,

`S(ABC) + S(B) ≤ S(AB) + S(BC)`.

This is the theorem of Lieb and Ruskai. Here it is the monotonicity of the relative entropy: the
mutual information `I(A:BC) = D(ρ_ABC‖ρ_A ⊗ ρ_BC)` does not increase when `C` is discarded.

The three-party space is `(A ⊗ B) ⊗ C`; the state of `BC` is obtained with the associativity of
the tensor product.

## Restriction: finite dimensions
All Hilbert spaces are finite-dimensional.

## Main definitions
- `reducedBC ρ`: the state of the parts `B` and `C`

## Main results
- `relativeEntropy_unitaryTransform`: invariance of the relative entropy
- `mutualInformation_le_of_reduced`: `I(A:B) ≤ I(A:BC)`
- `strong_subadditivity`: `S(ABC) + S(B) ≤ S(AB) + S(BC)`

## References
- E. H. Lieb, M. B. Ruskai, *Proof of the strong subadditivity of quantum-mechanical entropy*,
  J. Math. Phys. **14**, 1938 (1973)
- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, §11.4
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct ComplexOrder

namespace PhysicsMath.QuantumMechanics.Entropy

open Foundations Composite MixedStates MixedStates.DensityOperator
  StatisticalMechanics.Canonical

section Unitary

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  [CompleteSpace K]

/-- `log (U σ U†) = U (log σ) U†`. -/
theorem log_unitaryTransform_apply (U : H ≃ₗᵢ[ℂ] K) (σ : DensityOperator H) (v : K) :
    CFC.log (unitaryTransform U σ).op v = U (CFC.log σ.op (U.symm v)) := by
  have h : (CFC.log (unitaryTransform U σ).op).toLinearMap
      = (U.toLinearEquiv : H →ₗ[ℂ] K) ∘ₗ (CFC.log σ.op).toLinearMap
        ∘ₗ (U.symm.toLinearEquiv : K →ₗ[ℂ] H) := by
    refine (σ.eigenvectorBasis.map U).toBasis.ext fun i => ?_
    have h1 := diagonal_apply (σ.eigenvectorBasis.map U) σ.eigenvalues
      (isDistribution_eigenvalues σ) i
    have h2 : CFC.log (unitaryTransform U σ).op (σ.eigenvectorBasis.map U i)
        = (Real.log (σ.eigenvalues i) : ℂ) • σ.eigenvectorBasis.map U i :=
      cfc_apply_eigenvector (unitaryTransform U σ).isPositive.isSelfAdjoint h1 _
    have h3 : CFC.log σ.op (σ.eigenvectorBasis i)
        = (Real.log (σ.eigenvalues i) : ℂ) • σ.eigenvectorBasis i :=
      cfc_apply_eigenvector σ.isPositive.isSelfAdjoint (σ.op_apply_eigenvectorBasis i) _
    simp only [OrthonormalBasis.map_apply] at h2
    simp [h2, h3, -Complex.coe_smul]
  exact congrArg (fun T : K →ₗ[ℂ] K => T v) h

/-- **The relative entropy is invariant under unitary transformations.** -/
theorem relativeEntropy_unitaryTransform (U : H ≃ₗᵢ[ℂ] K) (ρ σ : DensityOperator H) :
    relativeEntropy (unitaryTransform U ρ) (unitaryTransform U σ) = relativeEntropy ρ σ := by
  have h : tr ((unitaryTransform U ρ).op * CFC.log (unitaryTransform U σ).op)
      = tr (ρ.op * CFC.log σ.op) :=
    tr_unitaryTransform_mul U ρ _ _ fun v => by
      rw [log_unitaryTransform_apply, U.symm_apply_apply, U.symm_apply_apply]
  rw [relativeEntropy, relativeEntropy, vonNeumannEntropy_unitaryTransform, h]

omit [CompleteSpace H] [CompleteSpace K] in
/-- The support condition is invariant under unitary transformations. -/
theorem supportedOn_unitaryTransform (U : H ≃ₗᵢ[ℂ] K) {ρ σ : DensityOperator H}
    (h : SupportedOn ρ σ) : SupportedOn (unitaryTransform U ρ) (unitaryTransform U σ) := by
  intro v hv
  rw [unitaryTransform_apply, U.map_eq_zero_iff] at hv
  rw [unitaryTransform_apply, h _ hv, map_zero]

omit [CompleteSpace H] [CompleteSpace K] in
/-- Transforming back gives the original state. -/
theorem unitaryTransform_symm_unitaryTransform (U : H ≃ₗᵢ[ℂ] K) (ρ : DensityOperator H) :
    unitaryTransform U.symm (unitaryTransform U ρ) = ρ := by
  refine DensityOperator.ext (ContinuousLinearMap.ext fun v => ?_)
  rw [unitaryTransform_apply, unitaryTransform_apply, U.symm_symm, U.symm_apply_apply,
    U.symm_apply_apply]

end Unitary

variable {A B C : Type*}
variable [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
  [CompleteSpace A]
variable [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
  [CompleteSpace B]
variable [NormedAddCommGroup C] [InnerProductSpace ℂ C] [FiniteDimensional ℂ C]
  [CompleteSpace C]

/-- The state of the parts `B` and `C` of a state of `(A ⊗ B) ⊗ C`. -/
noncomputable def reducedBC (ρ : DensityOperator ((A ⊗[ℂ] B) ⊗[ℂ] C)) :
    DensityOperator (B ⊗[ℂ] C) :=
  (unitaryTransform (TensorProduct.assocIsometry ℂ A B C) ρ).reducedSnd

variable (ρ : DensityOperator ((A ⊗[ℂ] B) ⊗[ℂ] C))

omit [CompleteSpace B] [CompleteSpace C] in
/-- The state of `A` is the same whether `C` is traced out first or together with `B`. -/
theorem reducedFst_assoc :
    (unitaryTransform (TensorProduct.assocIsometry ℂ A B C) ρ).reducedFst
      = ρ.reducedFst.reducedFst := by
  refine DensityOperator.ext (eq_of_tr_mul_eq fun X => ?_)
  rw [tr_reducedFst_mul, tr_reducedFst_mul, tr_reducedFst_mul]
  refine tr_unitaryTransform_mul _ _ _ _ fun v => ?_
  induction v using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x z =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | tmul x y => simp

omit [CompleteSpace A] [CompleteSpace C] in
/-- The state of `B` computed from the state of `BC` and from the state of `AB` agree. -/
theorem reducedFst_reducedBC : (reducedBC ρ).reducedFst = ρ.reducedFst.reducedSnd := by
  refine DensityOperator.ext (eq_of_tr_mul_eq fun Y => ?_)
  rw [reducedBC, tr_reducedFst_mul, tr_reducedSnd_mul, tr_reducedSnd_mul, tr_reducedFst_mul]
  refine tr_unitaryTransform_mul _ _ _ _ fun v => ?_
  induction v using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x z =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | tmul x y => simp

omit [CompleteSpace A] [CompleteSpace C] in
/-- Discarding `C` from the product `ρ_A ⊗ ρ_BC` gives `ρ_A ⊗ ρ_B`. -/
private theorem reducedFst_symm_tprod (α : DensityOperator A) (β : DensityOperator (B ⊗[ℂ] C)) :
    (unitaryTransform (TensorProduct.assocIsometry ℂ A B C).symm (tprod α β)).reducedFst
      = tprod α β.reducedFst := by
  set f := stdOrthonormalBasis ℂ C
  set a := stdOrthonormalBasis ℂ A
  set b := stdOrthonormalBasis ℂ B
  set U := TensorProduct.assocIsometry ℂ A B C with hU
  have hassoc : ∀ (x : A) (y : B) (z : C), U ((x ⊗ₜ y) ⊗ₜ z) = x ⊗ₜ (y ⊗ₜ z) :=
    fun x y z => by rw [hU]; simp
  have key : ∀ (x x' : A) (y y' : B),
      ⟪x ⊗ₜ[ℂ] y, (unitaryTransform U.symm (tprod α β)).reducedFst.op (x' ⊗ₜ[ℂ] y')⟫_ℂ
        = ⟪x ⊗ₜ[ℂ] y, (tprod α β.reducedFst).op (x' ⊗ₜ[ℂ] y')⟫_ℂ := by
    intro x x' y y'
    rw [inner_reducedFst _ f, tprod_op, TensorProduct.mapL_tmul, TensorProduct.inner_tmul,
      inner_reducedFst β f, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [unitaryTransform_apply, LinearIsometryEquiv.symm_symm, ← U.inner_map_map,
      U.apply_symm_apply, hassoc,
      hassoc, tprod_op, TensorProduct.mapL_tmul, TensorProduct.inner_tmul]
  refine DensityOperator.ext (op_eq_of_apply (a.tensorProduct b) fun k => ?_)
  refine (a.tensorProduct b).repr.injective (PiLp.ext fun l => ?_)
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
    OrthonormalBasis.tensorProduct_apply', OrthonormalBasis.tensorProduct_apply']
  exact key _ _ _ _

/-- **Discarding a part does not increase the mutual information**: `I(A:B) ≤ I(A:BC)`. -/
theorem mutualInformation_le_of_reduced :
    mutualInformation ρ.reducedFst
      ≤ mutualInformation (unitaryTransform (TensorProduct.assocIsometry ℂ A B C) ρ) := by
  set U := TensorProduct.assocIsometry ℂ A B C with hU
  set τ := unitaryTransform U ρ with hτ
  set σ := tprod τ.reducedFst τ.reducedSnd with hσ
  have hback : unitaryTransform U.symm τ = ρ := unitaryTransform_symm_unitaryTransform U ρ
  have hsupp : SupportedOn ρ (unitaryTransform U.symm σ) := by
    have := supportedOn_unitaryTransform U.symm (supportedOn_tprod_reduced τ)
    rwa [hback] at this
  have hmono := relativeEntropy_reducedFst_le hsupp
  have hD : relativeEntropy ρ (unitaryTransform U.symm σ) = relativeEntropy τ σ := by
    conv_lhs => rw [← hback]
    exact relativeEntropy_unitaryTransform _ _ _
  have hred : (unitaryTransform U.symm σ).reducedFst
      = tprod ρ.reducedFst.reducedFst ρ.reducedFst.reducedSnd := by
    rw [hσ, hU, reducedFst_symm_tprod]
    have h1 : τ.reducedFst = ρ.reducedFst.reducedFst := reducedFst_assoc ρ
    have h2 : τ.reducedSnd.reducedFst = ρ.reducedFst.reducedSnd := reducedFst_reducedBC ρ
    rw [h1, h2]
  rw [hred, hD, ← mutualInformation_eq_relativeEntropy,
    ← mutualInformation_eq_relativeEntropy] at hmono
  exact hmono

/-- **Strong subadditivity** (Lieb and Ruskai): `S(ABC) + S(B) ≤ S(AB) + S(BC)`. -/
theorem strong_subadditivity :
    vonNeumannEntropy ρ + vonNeumannEntropy ρ.reducedFst.reducedSnd
      ≤ vonNeumannEntropy ρ.reducedFst + vonNeumannEntropy (reducedBC ρ) := by
  have h := mutualInformation_le_of_reduced ρ
  rw [mutualInformation, mutualInformation, reducedFst_assoc,
    vonNeumannEntropy_unitaryTransform] at h
  rw [reducedBC]
  linarith

end PhysicsMath.QuantumMechanics.Entropy
