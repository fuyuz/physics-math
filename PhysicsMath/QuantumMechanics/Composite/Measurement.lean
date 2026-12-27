module

public import PhysicsMath.QuantumMechanics.Composite.Postulates
public import PhysicsMath.QuantumMechanics.Foundations.BornRule

/-!
# Local measurements

## Main definitions
- `localFst M`, `localSnd M`: the measurement with projections `P i ⊗ 1`, or `1 ⊗ P i`
- `jointMeasurement M₁ M₂`: the measurement with projections `P i ⊗ Q j`

## Main results
- `isJointLocalMeasurement_jointMeasurement`: the composition postulate can be satisfied
- `IsJointLocalMeasurement.observable_fst`, `observable_snd`: the observable of a local
  measurement is `A ⊗ 1`, or `1 ⊗ B`
- `IsJointLocalMeasurement.born_tmulState`: in a product state the joint probabilities are the
  products of the single probabilities

## References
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

/-- The measurement `M` of the first part, as a measurement of the composite system. -/
noncomputable def localFst (M : ProjectiveMeasurement H₁ ι) :
    ProjectiveMeasurement (H₁ ⊗[ℂ] H₂) ι where
  proj i := (M.proj i).rTensor H₂
  isStarProjection i := by
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem, ← ContinuousLinearMap.rTensor_mul,
        (M.isStarProjection i).isIdempotentElem.eq]
    · rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_rTensor, ← ContinuousLinearMap.star_eq_adjoint,
        (M.isStarProjection i).isSelfAdjoint.star_eq]
  sum_proj := by
    refine ContinuousLinearMap.coe_inj.mp (TensorProduct.ext' fun x y => ?_)
    simp [← TensorProduct.sum_tmul, M.sum_proj_apply]

/-- The measurement `M` of the second part, as a measurement of the composite system. -/
noncomputable def localSnd (M : ProjectiveMeasurement H₂ κ) :
    ProjectiveMeasurement (H₁ ⊗[ℂ] H₂) κ where
  proj j := (M.proj j).lTensor H₁
  isStarProjection j := by
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem, ← ContinuousLinearMap.lTensor_mul,
        (M.isStarProjection j).isIdempotentElem.eq]
    · rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_lTensor, ← ContinuousLinearMap.star_eq_adjoint,
        (M.isStarProjection j).isSelfAdjoint.star_eq]
  sum_proj := by
    refine ContinuousLinearMap.coe_inj.mp (TensorProduct.ext' fun x y => ?_)
    simp [← TensorProduct.tmul_sum, M.sum_proj_apply]

omit [FiniteDimensional ℂ H₁] [CompleteSpace H₁] [FiniteDimensional ℂ H₂] [CompleteSpace H₂] in
/-- `P ⊗ Q` is `P ⊗ 1` followed by `1 ⊗ Q`. -/
theorem mapL_apply_eq_lTensor_rTensor (P : H₁ →L[ℂ] H₁) (Q : H₂ →L[ℂ] H₂) (v : H₁ ⊗[ℂ] H₂) :
    TensorProduct.mapL P Q v = Q.lTensor H₁ (P.rTensor H₂ v) :=
  (DFunLike.congr_fun (ContinuousLinearMap.lTensor_comp_rTensor Q P) v).symm

/-- The measurement of the composite system with projections `P i ⊗ Q j`. -/
noncomputable def jointMeasurement (M₁ : ProjectiveMeasurement H₁ ι)
    (M₂ : ProjectiveMeasurement H₂ κ) : ProjectiveMeasurement (H₁ ⊗[ℂ] H₂) (ι × κ) where
  proj k := TensorProduct.mapL (M₁.proj k.1) (M₂.proj k.2)
  isStarProjection k := by
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem, ← TensorProduct.mapL_mul,
        (M₁.isStarProjection k.1).isIdempotentElem.eq,
        (M₂.isStarProjection k.2).isIdempotentElem.eq]
    · rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint, TensorProduct.adjoint_mapL,
        ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
        (M₁.isStarProjection k.1).isSelfAdjoint.star_eq,
        (M₂.isStarProjection k.2).isSelfAdjoint.star_eq]
  sum_proj := by
    refine ContinuousLinearMap.coe_inj.mp (TensorProduct.ext' fun x y => ?_)
    simp only [ContinuousLinearMap.coe_coe, _root_.sum_apply, TensorProduct.mapL_tmul,
      one_apply_eq_self, Fintype.sum_prod_type, ← TensorProduct.tmul_sum, M₂.sum_proj_apply,
      ← TensorProduct.sum_tmul, M₁.sum_proj_apply]

/-- **The composition postulate can be satisfied** for every pair of local measurements. -/
theorem isJointLocalMeasurement_jointMeasurement (M₁ : ProjectiveMeasurement H₁ ι)
    (M₂ : ProjectiveMeasurement H₂ κ) :
    IsJointLocalMeasurement M₁ M₂ (jointMeasurement M₁ M₂) :=
  ⟨fun _ _ => rfl⟩

namespace IsJointLocalMeasurement

variable {M₁ : ProjectiveMeasurement H₁ ι} {M₂ : ProjectiveMeasurement H₂ κ}
variable {N : ProjectiveMeasurement (H₁ ⊗[ℂ] H₂) (ι × κ)}

/-- Forgetting the outcome of the second part gives the projection `P i ⊗ 1`. -/
theorem sum_proj_snd (hN : IsJointLocalMeasurement M₁ M₂ N) (i : ι) :
    ∑ j, N.proj (i, j) = (M₁.proj i).rTensor H₂ := by
  refine ContinuousLinearMap.coe_inj.mp (TensorProduct.ext' fun x y => ?_)
  simp only [ContinuousLinearMap.coe_coe, _root_.sum_apply, hN.proj_eq, TensorProduct.mapL_tmul,
    ← TensorProduct.tmul_sum, M₂.sum_proj_apply, ContinuousLinearMap.rTensor_tmul]

/-- Forgetting the outcome of the first part gives the projection `1 ⊗ Q j`. -/
theorem sum_proj_fst (hN : IsJointLocalMeasurement M₁ M₂ N) (j : κ) :
    ∑ i, N.proj (i, j) = (M₂.proj j).lTensor H₁ := by
  refine ContinuousLinearMap.coe_inj.mp (TensorProduct.ext' fun x y => ?_)
  simp only [ContinuousLinearMap.coe_coe, _root_.sum_apply, hN.proj_eq, TensorProduct.mapL_tmul,
    ← TensorProduct.sum_tmul, M₁.sum_proj_apply, ContinuousLinearMap.lTensor_tmul]

/-- **An observable of the first part acts as `A ⊗ 1`**: if the joint measurement is assigned the
value `a i` of the first part, its observable is `(∑ i, a i • P i) ⊗ 1`. -/
theorem observable_fst (hN : IsJointLocalMeasurement M₁ M₂ N) (a : ι → ℝ) :
    N.observable (fun k => a k.1) = onFst (M₁.observable a) := by
  refine Subtype.ext (ContinuousLinearMap.coe_inj.mp (TensorProduct.ext' fun x y => ?_))
  change (N.observable (fun k => a k.1) : H₁ ⊗[ℂ] H₂ →L[ℂ] H₁ ⊗[ℂ] H₂) (x ⊗ₜ y)
    = (M₁.observable a : H₁ →L[ℂ] H₁) x ⊗ₜ y
  simp only [N.observable_apply, M₁.observable_apply, Fintype.sum_prod_type,
    TensorProduct.sum_tmul, TensorProduct.smul_tmul', hN.proj_eq, TensorProduct.mapL_tmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← TensorProduct.tmul_sum, M₂.sum_proj_apply]

/-- **An observable of the second part acts as `1 ⊗ B`**. -/
theorem observable_snd (hN : IsJointLocalMeasurement M₁ M₂ N) (b : κ → ℝ) :
    N.observable (fun k => b k.2) = onSnd (M₂.observable b) := by
  refine Subtype.ext (ContinuousLinearMap.coe_inj.mp (TensorProduct.ext' fun x y => ?_))
  change (N.observable (fun k => b k.2) : H₁ ⊗[ℂ] H₂ →L[ℂ] H₁ ⊗[ℂ] H₂) (x ⊗ₜ y)
    = x ⊗ₜ (M₂.observable b : H₂ →L[ℂ] H₂) y
  simp only [N.observable_apply, M₂.observable_apply, Fintype.sum_prod_type_right,
    ← Finset.smul_sum, TensorProduct.tmul_sum, TensorProduct.tmul_smul, hN.proj_eq,
    TensorProduct.mapL_tmul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← TensorProduct.sum_tmul, M₁.sum_proj_apply]

/-- **Product states give independent outcomes**: in the state `ψ ⊗ φ` the probability of the
joint outcome `(i, j)` is the product of the probability of `i` in `ψ` and that of `j` in `φ`. -/
theorem born_tmulState (hN : IsJointLocalMeasurement M₁ M₂ N) {ψ : State H₁} {φ : State H₂}
    {p : ι × κ → ℝ} {p₁ : ι → ℝ} {p₂ : κ → ℝ} (hp : IsBornDistribution N (tmulState ψ φ) p)
    (h₁ : IsBornDistribution M₁ ψ p₁) (h₂ : IsBornDistribution M₂ φ p₂) (i : ι) (j : κ) :
    p (i, j) = p₁ i * p₂ j := by
  rw [hp.born, h₁.born, h₂.born, hN.proj_eq, tmulState, TensorProduct.mapL_tmul,
    TensorProduct.norm_tmul, mul_pow]

end IsJointLocalMeasurement

end PhysicsMath.QuantumMechanics.Composite
