module

public import PhysicsMath.QuantumMechanics.Entropy.Measurement
public import PhysicsMath.QuantumMechanics.MixedStates.PartialTrace
public import PhysicsMath.StatisticalMechanics.Canonical.Composite

/-!
# Entropy of composite systems

The entropies of independent systems add. In general the entropy of the whole is at most the sum of
the entropies of the parts (**subadditivity**). The difference is the mutual information; it is the
relative entropy of the state to the product of its reduced states, so it vanishes exactly for
product states.

The tensor product and the partial traces are those of `Composite` and `MixedStates/PartialTrace`;
no further postulate is used.

## Restriction: finite dimensions
Both Hilbert spaces are finite-dimensional. The two parts are distinguishable.

## Main definitions
- `tprod ρ₁ ρ₂`: the product state `ρ₁ ⊗ ρ₂`
- `mutualInformation ρ`: `S(A) + S(B) - S(AB)`

## Main results
- `vonNeumannEntropy_tprod`: `S(ρ₁ ⊗ ρ₂) = S(ρ₁) + S(ρ₂)`
- `mutualInformation_eq_relativeEntropy`: `I(A:B) = D(ρ‖ρ_A ⊗ ρ_B)`
- `vonNeumannEntropy_le_add`: subadditivity
- `vonNeumannEntropy_eq_add_iff`: equality holds exactly for `ρ = ρ_A ⊗ ρ_B`

## References
- H. Araki, E. H. Lieb, *Entropy inequalities*, Commun. Math. Phys. **18**, 160 (1970)
- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, §11.3
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct ComplexOrder
open Real InnerProductSpace

namespace PhysicsMath.QuantumMechanics.Entropy

open Foundations Composite MixedStates MixedStates.DensityOperator
  StatisticalMechanics.Canonical

variable {H₁ H₂ : Type*}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
  [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
  [CompleteSpace H₂]

/-- The orthonormal basis `eᵢ ⊗ fⱼ` of products of eigenvectors of `ρ₁` and `ρ₂`. -/
noncomputable def productEigenbasis (ρ₁ : DensityOperator H₁) (ρ₂ : DensityOperator H₂) :
    OrthonormalBasis (Fin (Module.finrank ℂ H₁) × Fin (Module.finrank ℂ H₂)) ℂ (H₁ ⊗[ℂ] H₂) :=
  ρ₁.eigenvectorBasis.tensorProduct ρ₂.eigenvectorBasis

/-- The product state `ρ₁ ⊗ ρ₂`. -/
noncomputable def tprod (ρ₁ : DensityOperator H₁) (ρ₂ : DensityOperator H₂) :
    DensityOperator (H₁ ⊗[ℂ] H₂) :=
  diagonal (productEigenbasis ρ₁ ρ₂) (productDistribution ρ₁.eigenvalues ρ₂.eigenvalues)
    (isDistribution_productDistribution (isDistribution_eigenvalues ρ₁)
      (isDistribution_eigenvalues ρ₂))

variable (ρ₁ : DensityOperator H₁) (ρ₂ : DensityOperator H₂)

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- `eᵢ ⊗ fⱼ` is an eigenvector of `ρ₁ ⊗ ρ₂` with eigenvalue `λᵢ μⱼ`. -/
theorem tprod_apply (k : Fin (Module.finrank ℂ H₁) × Fin (Module.finrank ℂ H₂)) :
    (tprod ρ₁ ρ₂).op (productEigenbasis ρ₁ ρ₂ k)
      = ((ρ₁.eigenvalues k.1 * ρ₂.eigenvalues k.2 : ℝ) : ℂ) • productEigenbasis ρ₁ ρ₂ k :=
  diagonal_apply _ _ _ _

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- The operator of the product state is `ρ₁ ⊗ ρ₂`. -/
theorem tprod_op : (tprod ρ₁ ρ₂).op = TensorProduct.mapL ρ₁.op ρ₂.op := by
  refine op_eq_of_apply (productEigenbasis ρ₁ ρ₂) fun k => ?_
  rw [tprod_apply, productEigenbasis, OrthonormalBasis.tensorProduct_apply',
    TensorProduct.mapL_tmul, ρ₁.op_apply_eigenvectorBasis, ρ₂.op_apply_eigenvectorBasis,
    TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, ← Complex.ofReal_mul,
    mul_comm]

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- The entropies of independent systems add: `S(ρ₁ ⊗ ρ₂) = S(ρ₁) + S(ρ₂)`. -/
theorem vonNeumannEntropy_tprod :
    vonNeumannEntropy (tprod ρ₁ ρ₂) = vonNeumannEntropy ρ₁ + vonNeumannEntropy ρ₂ := by
  rw [tprod, vonNeumannEntropy_diagonal]
  exact entropy_productDistribution (isDistribution_eigenvalues ρ₁)
    (isDistribution_eigenvalues ρ₂)

/-! ### The marginal distributions of a state in a product basis -/

section Marginal

variable (ρ : DensityOperator (H₁ ⊗[ℂ] H₂)) {ι κ : Type*} [Fintype ι] [Fintype κ]
  (e : OrthonormalBasis ι ℂ H₁) (f : OrthonormalBasis κ ℂ H₂)

omit [CompleteSpace H₂] in
/-- The outcome probabilities of the first part are the marginals of those of the whole. -/
theorem sum_outcomeProb_fst (i : ι) :
    ∑ j, outcomeProb ρ (e.tensorProduct f) (i, j) = outcomeProb ρ.reducedFst e i := by
  classical
  have h : ∀ k : ι × κ, (rankOne ℂ (e i) (e i)).rTensor H₂ (e.tensorProduct f k)
      = if k.1 = i then e.tensorProduct f k else 0 := fun k => by
    rw [OrthonormalBasis.tensorProduct_apply', ContinuousLinearMap.rTensor_tmul, rankOne_apply,
      e.inner_eq_ite]
    by_cases hk : k.1 = i
    · simp [hk]
    · simp [hk, Ne.symm hk]
  rw [outcomeProb_eq_expectation ρ.reducedFst, expectation_reducedFst,
    DensityOperator.expectation, tr_eq_sum_inner (e.tensorProduct f), Complex.re_sum,
    Fintype.sum_prod_type, Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_apply_eq_comp, h, ite_eq_left rfl, outcomeProb]
  · intro k _ hk
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [mul_apply_eq_comp, h, ite_eq_right hk, map_zero, inner_zero_right, Complex.zero_re]
  · exact fun hi => absurd (Finset.mem_univ i) hi

omit [CompleteSpace H₁] in
/-- The outcome probabilities of the second part are the marginals of those of the whole. -/
theorem sum_outcomeProb_snd (j : κ) :
    ∑ i, outcomeProb ρ (e.tensorProduct f) (i, j) = outcomeProb ρ.reducedSnd f j := by
  classical
  have h : ∀ k : ι × κ, (rankOne ℂ (f j) (f j)).lTensor H₁ (e.tensorProduct f k)
      = if k.2 = j then e.tensorProduct f k else 0 := fun k => by
    rw [OrthonormalBasis.tensorProduct_apply', ContinuousLinearMap.lTensor_tmul, rankOne_apply,
      f.inner_eq_ite]
    by_cases hk : k.2 = j
    · simp [hk]
    · simp [hk, Ne.symm hk]
  have hj : outcomeProb ρ.reducedSnd f j = (tr (ρ.op * (rankOne ℂ (f j) (f j)).lTensor H₁)).re := by
    rw [outcomeProb_eq_expectation, DensityOperator.expectation, tr_reducedSnd_mul]
  rw [hj, tr_eq_sum_inner (e.tensorProduct f), Complex.re_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j]
  · rw [mul_apply_eq_comp, h, ite_eq_left rfl, outcomeProb]
  · intro k _ hk
    rw [mul_apply_eq_comp, h, ite_eq_right hk, map_zero, inner_zero_right, Complex.zero_re]
  · exact fun hj => absurd (Finset.mem_univ j) hj

end Marginal

omit [CompleteSpace H₁] in
/-- In an eigenbasis the outcome probabilities are the eigenvalues. -/
theorem outcomeProb_eigenvectorBasis (ρ : DensityOperator H₁) :
    outcomeProb ρ ρ.eigenvectorBasis = ρ.eigenvalues := funext fun i => by
  rw [outcomeProb, ρ.op_apply_eigenvectorBasis, inner_smul_right, inner_self_eq_norm_sq_to_K,
    ρ.eigenvectorBasis.norm_eq_one]
  simp

omit [CompleteSpace H₂] in
/-- The reduced state of the first part of a product state is its first factor. -/
@[simp]
theorem reducedFst_tprod : (tprod ρ₁ ρ₂).reducedFst = ρ₁ := by
  refine (reducedFst_unique _ _ fun A => ?_).symm
  rw [tr_mul_comm, tr_mul_comm (tprod ρ₁ ρ₂).op, tr_eq_sum_inner ρ₁.eigenvectorBasis,
    tr_eq_sum_inner (productEigenbasis ρ₁ ρ₂), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ∀ j, ⟪productEigenbasis ρ₁ ρ₂ (i, j),
        (A.rTensor H₂ * (tprod ρ₁ ρ₂).op) (productEigenbasis ρ₁ ρ₂ (i, j))⟫_ℂ
      = (ρ₂.eigenvalues j : ℂ) * ⟪ρ₁.eigenvectorBasis i,
          (A * ρ₁.op) (ρ₁.eigenvectorBasis i)⟫_ℂ := fun j => by
    have hb : productEigenbasis ρ₁ ρ₂ (i, j)
        = ρ₁.eigenvectorBasis i ⊗ₜ[ℂ] ρ₂.eigenvectorBasis j :=
      OrthonormalBasis.tensorProduct_apply' _ _ _
    rw [mul_apply_eq_comp, mul_apply_eq_comp, tprod_op, hb, TensorProduct.mapL_tmul,
      ContinuousLinearMap.rTensor_tmul, ρ₂.op_apply_eigenvectorBasis]
    rw [TensorProduct.inner_tmul, inner_smul_right, inner_self_eq_norm_sq_to_K
      (ρ₂.eigenvectorBasis j), ρ₂.eigenvectorBasis.norm_eq_one]
    simp [mul_comm]
  simp only [h, ← Finset.sum_mul, ← Complex.ofReal_sum, ρ₂.sum_eigenvalues, Complex.ofReal_one,
    one_mul]

omit [CompleteSpace H₁] in
/-- The reduced state of the second part of a product state is its second factor. -/
@[simp]
theorem reducedSnd_tprod : (tprod ρ₁ ρ₂).reducedSnd = ρ₂ := by
  refine DensityOperator.ext (eq_of_tr_mul_eq fun B => ?_)
  rw [tr_reducedSnd_mul, tr_mul_comm, tr_mul_comm ρ₂.op, tr_eq_sum_inner ρ₂.eigenvectorBasis,
    tr_eq_sum_inner (productEigenbasis ρ₁ ρ₂), Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : ∀ i, ⟪productEigenbasis ρ₁ ρ₂ (i, j),
        (B.lTensor H₁ * (tprod ρ₁ ρ₂).op) (productEigenbasis ρ₁ ρ₂ (i, j))⟫_ℂ
      = (ρ₁.eigenvalues i : ℂ) * ⟪ρ₂.eigenvectorBasis j,
          (B * ρ₂.op) (ρ₂.eigenvectorBasis j)⟫_ℂ := fun i => by
    have hb : productEigenbasis ρ₁ ρ₂ (i, j)
        = ρ₁.eigenvectorBasis i ⊗ₜ[ℂ] ρ₂.eigenvectorBasis j :=
      OrthonormalBasis.tensorProduct_apply' _ _ _
    rw [mul_apply_eq_comp, mul_apply_eq_comp, tprod_op, hb, TensorProduct.mapL_tmul,
      ContinuousLinearMap.lTensor_tmul, ρ₁.op_apply_eigenvectorBasis]
    rw [TensorProduct.inner_tmul, inner_smul_right, inner_self_eq_norm_sq_to_K
      (ρ₁.eigenvectorBasis i), ρ₁.eigenvectorBasis.norm_eq_one]
    simp [mul_comm]
  simp only [h, ← Finset.sum_mul, ← Complex.ofReal_sum, ρ₁.sum_eigenvalues, Complex.ofReal_one,
    one_mul]

/-! ### Matrix elements of the reduced state -/

omit [CompleteSpace H₂] in
/-- `⟪v, ρ_A w⟫ = ∑ k, ⟪v ⊗ fₖ, ρ (w ⊗ fₖ)⟫` for an orthonormal basis `f` of the second part. -/
theorem inner_reducedFst (ρ : DensityOperator (H₁ ⊗[ℂ] H₂)) {κ : Type*} [Fintype κ]
    (f : OrthonormalBasis κ ℂ H₂) (v w : H₁) :
    ⟪v, ρ.reducedFst.op w⟫_ℂ = ∑ k, ⟪v ⊗ₜ[ℂ] f k, ρ.op (w ⊗ₜ[ℂ] f k)⟫_ℂ := by
  set e := stdOrthonormalBasis ℂ H₁ with he
  have hsmul : ∀ (c : ℂ) (x y : H₁ ⊗[ℂ] H₂), ⟪x, c • y⟫_ℂ = c * ⟪x, y⟫_ℂ :=
    fun c x y => inner_smul_right x y c
  have hsmul' : ∀ (c : ℂ) (x y : H₁ ⊗[ℂ] H₂), ⟪c • x, y⟫_ℂ = starRingEnd ℂ c * ⟪x, y⟫_ℂ :=
    fun c x y => inner_smul_left x y c
  rw [← tr_mul_rankOne ρ.reducedFst.op w v, tr_reducedFst_mul,
    tr_eq_sum_inner (e.tensorProduct f), Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_rhs => rw [← e.sum_repr' v]
  rw [TensorProduct.sum_tmul, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [OrthonormalBasis.tensorProduct_apply', mul_apply_eq_comp, ContinuousLinearMap.rTensor_tmul,
    rankOne_apply, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', map_smul, hsmul,
    hsmul', inner_conj_symm]

/-! ### Subadditivity -/

variable (ρ : DensityOperator (H₁ ⊗[ℂ] H₂))

/-- The mutual information `S(A) + S(B) - S(AB)` of the two parts. -/
noncomputable def mutualInformation : ℝ :=
  vonNeumannEntropy ρ.reducedFst + vonNeumannEntropy ρ.reducedSnd - vonNeumannEntropy ρ

private theorem sum_prob_fst (i : Fin (Module.finrank ℂ H₁)) :
    ∑ j, outcomeProb ρ (productEigenbasis ρ.reducedFst ρ.reducedSnd) (i, j)
      = ρ.reducedFst.eigenvalues i := by
  rw [productEigenbasis, sum_outcomeProb_fst, outcomeProb_eigenvectorBasis]

private theorem sum_prob_snd (j : Fin (Module.finrank ℂ H₂)) :
    ∑ i, outcomeProb ρ (productEigenbasis ρ.reducedFst ρ.reducedSnd) (i, j)
      = ρ.reducedSnd.eigenvalues j := by
  rw [productEigenbasis, sum_outcomeProb_snd, outcomeProb_eigenvectorBasis]

/-- The probability of `(i, j)` vanishes if one of the two marginal probabilities does. -/
private theorem prob_eq_zero (k : Fin (Module.finrank ℂ H₁) × Fin (Module.finrank ℂ H₂))
    (h : ρ.reducedFst.eigenvalues k.1 * ρ.reducedSnd.eigenvalues k.2 = 0) :
    outcomeProb ρ (productEigenbasis ρ.reducedFst ρ.reducedSnd) k = 0 := by
  have hnn := (isDistribution_outcomeProb ρ
    (productEigenbasis ρ.reducedFst ρ.reducedSnd)).nonneg
  obtain ⟨i, j⟩ := k
  rcases mul_eq_zero.mp h with h | h
  · rw [← sum_prob_fst, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => hnn _] at h
    exact h j (Finset.mem_univ _)
  · rw [← sum_prob_snd, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => hnn _] at h
    exact h i (Finset.mem_univ _)

/-- Every state is supported on the product of its reduced states. -/
theorem supportedOn_tprod_reduced : SupportedOn ρ (tprod ρ.reducedFst ρ.reducedSnd) := by
  intro v hv
  set b := productEigenbasis ρ.reducedFst ρ.reducedSnd with hb
  conv_lhs => rw [← b.sum_repr' v]
  rw [map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h : ⟪b k, (tprod ρ.reducedFst ρ.reducedSnd).op v⟫_ℂ
      = ((ρ.reducedFst.eigenvalues k.1 * ρ.reducedSnd.eigenvalues k.2 : ℝ) : ℂ)
        * ⟪b k, v⟫_ℂ := by
    have := (tprod ρ.reducedFst ρ.reducedSnd).isPositive.isSymmetric (b k) v
    simp only [ContinuousLinearMap.coe_coe] at this
    rw [← this, hb, tprod_apply]
    have key : ∀ (c : ℂ) (x y : H₁ ⊗[ℂ] H₂), ⟪c • x, y⟫_ℂ = starRingEnd ℂ c * ⟪x, y⟫_ℂ :=
      fun c x y => inner_smul_left x y c
    rw [key, Complex.conj_ofReal]
  rw [hv, inner_zero_right, eq_comm, mul_eq_zero, Complex.ofReal_eq_zero] at h
  rw [map_smul]
  rcases h with h | h
  · rw [apply_eq_zero_of_re_inner_eq_zero ρ (prob_eq_zero ρ k h), smul_zero]
  · rw [h, zero_smul]

/-- **The mutual information is the relative entropy to the product of the reduced states.** -/
theorem mutualInformation_eq_relativeEntropy :
    mutualInformation ρ = relativeEntropy ρ (tprod ρ.reducedFst ρ.reducedSnd) := by
  set b := productEigenbasis ρ.reducedFst ρ.reducedSnd with hb
  have htr : (tr (ρ.op * CFC.log (tprod ρ.reducedFst ρ.reducedSnd).op)).re
      = ∑ k, outcomeProb ρ b k
          * log (ρ.reducedFst.eigenvalues k.1 * ρ.reducedSnd.eigenvalues k.2) := by
    rw [tr_eq_sum_inner b, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_apply_eq_comp, CFC.log, cfc_apply_eigenvector
      (tprod ρ.reducedFst ρ.reducedSnd).isPositive.isSelfAdjoint (tprod_apply _ _ k), map_smul]
    have key : ∀ (c : ℂ) (x y : H₁ ⊗[ℂ] H₂), ⟪x, c • y⟫_ℂ = c * ⟪x, y⟫_ℂ :=
      fun c x y => inner_smul_right x y c
    rw [key, Complex.re_ofReal_mul, mul_comm, outcomeProb, hb]
  have hlog : ∀ k, outcomeProb ρ b k
        * log (ρ.reducedFst.eigenvalues k.1 * ρ.reducedSnd.eigenvalues k.2)
      = outcomeProb ρ b k * log (ρ.reducedFst.eigenvalues k.1)
        + outcomeProb ρ b k * log (ρ.reducedSnd.eigenvalues k.2) := fun k => by
    by_cases h : ρ.reducedFst.eigenvalues k.1 * ρ.reducedSnd.eigenvalues k.2 = 0
    · rw [hb, prob_eq_zero ρ k h]
      simp
    · rw [log_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h), mul_add]
  have h1 : ∑ k, outcomeProb ρ b k * log (ρ.reducedFst.eigenvalues k.1)
      = -vonNeumannEntropy ρ.reducedFst := by
    rw [Fintype.sum_prod_type, vonNeumannEntropy, entropy, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [← Finset.sum_mul, hb, sum_prob_fst, negMulLog, neg_mul, neg_neg]
  have h2 : ∑ k, outcomeProb ρ b k * log (ρ.reducedSnd.eigenvalues k.2)
      = -vonNeumannEntropy ρ.reducedSnd := by
    rw [Fintype.sum_prod_type_right, vonNeumannEntropy, entropy, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    rw [← Finset.sum_mul, hb, sum_prob_snd, negMulLog, neg_mul, neg_neg]
  rw [relativeEntropy, htr]
  simp only [hlog, Finset.sum_add_distrib, h1, h2, mutualInformation]
  ring

/-- The mutual information is nonnegative. -/
theorem mutualInformation_nonneg : 0 ≤ mutualInformation ρ := by
  rw [mutualInformation_eq_relativeEntropy]
  exact relativeEntropy_nonneg (supportedOn_tprod_reduced ρ)

/-- **Subadditivity**: `S(AB) ≤ S(A) + S(B)`. -/
theorem vonNeumannEntropy_le_add :
    vonNeumannEntropy ρ
      ≤ vonNeumannEntropy ρ.reducedFst + vonNeumannEntropy ρ.reducedSnd := by
  have := mutualInformation_nonneg ρ
  rw [mutualInformation] at this
  linarith

/-- The mutual information vanishes exactly for the product of the reduced states. -/
theorem mutualInformation_eq_zero_iff :
    mutualInformation ρ = 0 ↔ ρ = tprod ρ.reducedFst ρ.reducedSnd := by
  rw [mutualInformation_eq_relativeEntropy,
    relativeEntropy_eq_zero_iff (supportedOn_tprod_reduced ρ)]

/-- **Equality in subadditivity** holds exactly for product states. -/
theorem vonNeumannEntropy_eq_add_iff :
    vonNeumannEntropy ρ = vonNeumannEntropy ρ.reducedFst + vonNeumannEntropy ρ.reducedSnd
      ↔ ∃ (σ₁ : DensityOperator H₁) (σ₂ : DensityOperator H₂), ρ = tprod σ₁ σ₂ := by
  constructor
  · intro h
    refine ⟨_, _, (mutualInformation_eq_zero_iff ρ).mp ?_⟩
    rw [mutualInformation, h, sub_self]
  · rintro ⟨σ₁, σ₂, rfl⟩
    rw [reducedFst_tprod, reducedSnd_tprod, vonNeumannEntropy_tprod]

end PhysicsMath.QuantumMechanics.Entropy
