module

public import PhysicsMath.QuantumMechanics.Composite.NoSignalling
public import PhysicsMath.QuantumMechanics.MixedStates.Basic

/-!
# Reduced density operators

If the composite system is in the state `ρ`, the expectation values of all observables of the first
part alone are those of one density operator `ρ₁` on `H₁`, the partial trace of `ρ` over `H₂`:
`Tr (ρ₁ A) = Tr (ρ (A ⊗ 1))`.

## Main definitions
- `DensityOperator.reducedFst ρ`, `DensityOperator.reducedSnd ρ`: the partial traces

## Main results
- `DensityOperator.tr_reducedFst_mul`: `Tr (ρ₁ A) = Tr (ρ (A ⊗ 1))` for all `A`
- `DensityOperator.reducedFst_unique`: this determines `ρ₁`
- `DensityOperator.sum_born_eq_expectation_reducedFst`: the probabilities of local measurements
  on the first part are `Tr (ρ₁ P i)`
- `DensityOperator.reducedFst_tmulState`: a product state has pure parts

## References
- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, §2.4.3
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct

namespace PhysicsMath.QuantumMechanics.MixedStates.DensityOperator

open Foundations Composite InnerProductSpace

variable {H₁ H₂ : Type*}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
  [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
  [CompleteSpace H₂]

/-- `Tr (S† ρ S A) = Tr (ρ (S A S†))`: the trace is cyclic also for maps between two spaces. -/
theorem tr_adjoint_conj_mul (S : H₁ →L[ℂ] H₂) (T : H₂ →L[ℂ] H₂) (A : H₁ →L[ℂ] H₁) :
    tr ((S.adjoint ∘L T ∘L S) * A) = tr (T * (S ∘L A ∘L S.adjoint)) :=
  LinearMap.trace_comp_comm' ((T ∘L S ∘L A : H₁ →L[ℂ] H₂) : H₁ →ₗ[ℂ] H₂)
    (S.adjoint : H₂ →ₗ[ℂ] H₁)

/-- If the maps `V k : H₁ → H` satisfy `∑ k, V k A V k† = E A` for all `A`, then
`∑ k, V k† ρ V k` is a density operator. It is the common part of the two partial traces. -/
noncomputable def sumAdjointConj {κ : Type*} [Fintype κ] (ρ : DensityOperator H₂)
    (V : κ → H₁ →L[ℂ] H₂) (hV : ∑ k, V k ∘L (V k).adjoint = 1) : DensityOperator H₁ where
  op := ∑ k, (V k).adjoint ∘L ρ.op ∘L V k
  isPositive := ContinuousLinearMap.isPositive_sum _ fun k _ => ρ.isPositive.adjoint_conj (V k)
  tr_op := by
    have h : ∀ k, tr ((V k).adjoint ∘L ρ.op ∘L V k) = tr (ρ.op * (V k ∘L (V k).adjoint)) :=
      fun k => by
        have := tr_adjoint_conj_mul (V k) ρ.op 1
        rwa [mul_one] at this
    rw [tr_sum]
    simp only [h]
    rw [← tr_sum, ← Finset.mul_sum, hV, mul_one, ρ.tr_op]

/-- The trace of `sumAdjointConj` against `A`. -/
theorem tr_sumAdjointConj_mul {κ : Type*} [Fintype κ] (ρ : DensityOperator H₂)
    (V : κ → H₁ →L[ℂ] H₂) (hV : ∑ k, V k ∘L (V k).adjoint = 1) (A : H₁ →L[ℂ] H₁) :
    tr ((ρ.sumAdjointConj V hV).op * A) = tr (ρ.op * ∑ k, V k ∘L A ∘L (V k).adjoint) := by
  simp only [sumAdjointConj, Finset.sum_mul, Finset.mul_sum, tr_sum, tr_adjoint_conj_mul]

/-- The map `x ↦ x ⊗ b`. -/
noncomputable def tmulRight (b : H₂) : H₁ →L[ℂ] H₁ ⊗[ℂ] H₂ := (TensorProduct.mkL ℂ H₁ H₂).flip b

/-- The map `y ↦ a ⊗ y`. -/
noncomputable def tmulLeft (a : H₁) : H₂ →L[ℂ] H₁ ⊗[ℂ] H₂ := TensorProduct.mkL ℂ H₁ H₂ a

omit [CompleteSpace H₂] in
/-- The adjoint of `x ↦ x ⊗ b` contracts the second factor with `b`. -/
theorem adjoint_tmulRight_tmul (b : H₂) (x : H₁) (y : H₂) :
    (tmulRight (H₁ := H₁) b).adjoint (x ⊗ₜ y) = ⟪b, y⟫_ℂ • x := by
  refine ext_inner_left ℂ fun z => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_smul_right, mul_comm]
  exact TensorProduct.inner_tmul ℂ z x b y

omit [CompleteSpace H₁] in
/-- The adjoint of `y ↦ a ⊗ y` contracts the first factor with `a`. -/
theorem adjoint_tmulLeft_tmul (a x : H₁) (y : H₂) :
    (tmulLeft (H₂ := H₂) a).adjoint (x ⊗ₜ y) = ⟪a, x⟫_ℂ • y := by
  refine ext_inner_left ℂ fun z => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_smul_right]
  exact TensorProduct.inner_tmul ℂ a x z y

omit [CompleteSpace H₂] in
/-- `∑ k, (· ⊗ bₖ) A (· ⊗ bₖ)† = A ⊗ 1` for an orthonormal basis `b` of the second factor. -/
theorem sum_tmulRight_conj {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℂ H₂)
    (A : H₁ →L[ℂ] H₁) :
    ∑ k, tmulRight (b k) ∘L A ∘L (tmulRight (b k)).adjoint = A.rTensor H₂ := by
  refine ContinuousLinearMap.coe_inj.mp (TensorProduct.ext' fun x y => ?_)
  have h : ∀ k, tmulRight (b k) (A ((tmulRight (H₁ := H₁) (b k)).adjoint (x ⊗ₜ y)))
      = A x ⊗ₜ (⟪b k, y⟫_ℂ • b k) := fun k => by
    rw [adjoint_tmulRight_tmul, map_smul, map_smul, TensorProduct.tmul_smul]
    rfl
  simp only [ContinuousLinearMap.coe_coe, _root_.sum_apply, ContinuousLinearMap.comp_apply, h,
    ← TensorProduct.tmul_sum, b.sum_repr', ContinuousLinearMap.rTensor_tmul]

omit [CompleteSpace H₁] in
/-- `∑ k, (aₖ ⊗ ·) B (aₖ ⊗ ·)† = 1 ⊗ B` for an orthonormal basis `a` of the first factor. -/
theorem sum_tmulLeft_conj {κ : Type*} [Fintype κ] (a : OrthonormalBasis κ ℂ H₁)
    (B : H₂ →L[ℂ] H₂) :
    ∑ k, tmulLeft (a k) ∘L B ∘L (tmulLeft (a k)).adjoint = B.lTensor H₁ := by
  refine ContinuousLinearMap.coe_inj.mp (TensorProduct.ext' fun x y => ?_)
  have h : ∀ k, tmulLeft (a k) (B ((tmulLeft (H₂ := H₂) (a k)).adjoint (x ⊗ₜ y)))
      = (⟪a k, x⟫_ℂ • a k) ⊗ₜ B y := fun k => by
    rw [adjoint_tmulLeft_tmul, map_smul, map_smul, ← TensorProduct.smul_tmul']
    rfl
  simp only [ContinuousLinearMap.coe_coe, _root_.sum_apply, ContinuousLinearMap.comp_apply, h,
    ← TensorProduct.sum_tmul, a.sum_repr', ContinuousLinearMap.lTensor_tmul]

/-- The reduced density operator of the first part: the partial trace over the second. -/
noncomputable def reducedFst (ρ : DensityOperator (H₁ ⊗[ℂ] H₂)) : DensityOperator H₁ :=
  ρ.sumAdjointConj (fun k => tmulRight (stdOrthonormalBasis ℂ H₂ k)) (by
    have h := sum_tmulRight_conj (stdOrthonormalBasis ℂ H₂) (1 : H₁ →L[ℂ] H₁)
    rw [ContinuousLinearMap.rTensor_one] at h
    exact h)

/-- The reduced density operator of the second part: the partial trace over the first. -/
noncomputable def reducedSnd (ρ : DensityOperator (H₁ ⊗[ℂ] H₂)) : DensityOperator H₂ :=
  ρ.sumAdjointConj (fun k => tmulLeft (stdOrthonormalBasis ℂ H₁ k)) (by
    have h := sum_tmulLeft_conj (stdOrthonormalBasis ℂ H₁) (1 : H₂ →L[ℂ] H₂)
    rw [ContinuousLinearMap.lTensor_one] at h
    exact h)

omit [CompleteSpace H₂] in
/-- **Partial trace**: `Tr (ρ₁ A) = Tr (ρ (A ⊗ 1))`. -/
theorem tr_reducedFst_mul (ρ : DensityOperator (H₁ ⊗[ℂ] H₂)) (A : H₁ →L[ℂ] H₁) :
    tr (ρ.reducedFst.op * A) = tr (ρ.op * A.rTensor H₂) := by
  rw [reducedFst, tr_sumAdjointConj_mul, sum_tmulRight_conj]

omit [CompleteSpace H₁] in
/-- `Tr (ρ₂ B) = Tr (ρ (1 ⊗ B))`. -/
theorem tr_reducedSnd_mul (ρ : DensityOperator (H₁ ⊗[ℂ] H₂)) (B : H₂ →L[ℂ] H₂) :
    tr (ρ.reducedSnd.op * B) = tr (ρ.op * B.lTensor H₁) := by
  rw [reducedSnd, tr_sumAdjointConj_mul, sum_tmulLeft_conj]

omit [CompleteSpace H₂] in
/-- The expectation values of `ρ₁` are those of the observables `A ⊗ 1`. -/
theorem expectation_reducedFst (ρ : DensityOperator (H₁ ⊗[ℂ] H₂)) (A : H₁ →L[ℂ] H₁) :
    ρ.reducedFst.expectation A = ρ.expectation (A.rTensor H₂) := by
  rw [expectation, expectation, tr_reducedFst_mul]

omit [CompleteSpace H₂] in
/-- The reduced density operator is the only density operator with these traces. -/
theorem reducedFst_unique (ρ : DensityOperator (H₁ ⊗[ℂ] H₂)) (σ : DensityOperator H₁)
    (h : ∀ A : H₁ →L[ℂ] H₁, tr (σ.op * A) = tr (ρ.op * A.rTensor H₂)) : σ = ρ.reducedFst :=
  DensityOperator.ext (eq_of_tr_mul_eq fun A => by rw [h, tr_reducedFst_mul])

/-- The probability of the outcome `i` of a local measurement on the first part, when the whole is
in the pure state `ψ`, is `Tr (ρ₁ P i)`. -/
theorem sum_born_eq_expectation_reducedFst {ι κ : Type*} [Fintype ι] [Fintype κ]
    {M₁ : ProjectiveMeasurement H₁ ι} {M₂ : ProjectiveMeasurement H₂ κ}
    {N : ProjectiveMeasurement (H₁ ⊗[ℂ] H₂) (ι × κ)} (hN : IsJointLocalMeasurement M₁ M₂ N)
    {ψ : State (H₁ ⊗[ℂ] H₂)} {p : ι × κ → ℝ} (hp : IsBornDistribution N ψ p) (i : ι) :
    ∑ j, p (i, j) = (ofState ψ).reducedFst.expectation (M₁.proj i) := by
  rw [hN.sum_snd hp, expectation_reducedFst, expectation_ofState]
  exact (localFst (H₂ := H₂) M₁).norm_sq_proj i ψ.vec

omit [CompleteSpace H₂] in
/-- The reduced state of a product state `ψ ⊗ φ` is the pure state `ψ`. -/
theorem reducedFst_tmulState (ψ : State H₁) (φ : State H₂) :
    (ofState (tmulState ψ φ)).reducedFst = ofState ψ := by
  refine (reducedFst_unique _ _ fun A => ?_).symm
  have h1 : ⟪φ.vec, φ.vec⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, φ.norm_vec]
    simp
  have h2 := TensorProduct.inner_tmul ℂ ψ.vec (A ψ.vec) φ.vec φ.vec
  rw [h1, mul_one] at h2
  rw [tr_ofState_mul, tr_ofState_mul]
  exact h2.symm

end PhysicsMath.QuantumMechanics.MixedStates.DensityOperator
