module

public import PhysicsMath.QuantumMechanics.Entropy.Composite
public import PhysicsMath.QuantumMechanics.Entropy.Pure

/-!
# A reference that is decoupled from two parts

A pure state of four parts `R`, `A`, `B`, `C`, in which the reference `R` is maximally entangled
with the rest and neither `A` nor `B` alone knows anything about `R` (`ρ_RA = ρ_R ⊗ ρ_A`,
`ρ_RB = ρ_R ⊗ ρ_B`), needs `dim R ≤ dim C`. This is the argument of Cerf and Cleve: with the
entropies, `S(R) + S(A) = S(RA) = S(BC) ≤ S(B) + S(C)`, the same with `A` and `B` exchanged, and
the sum of the two.

## Physical assumptions
None beyond the postulates of quantum mechanics and of composite systems.

## Main results
- `card_le_of_decoupled`

## Not covered
Infinite dimensions and approximate decoupling.

## References
- N. J. Cerf, R. Cleve, *Information-theoretic interpretation of quantum error-correcting codes*,
  Phys. Rev. A **56**, 1721 (1997), doi 10.1103/PhysRevA.56.1721
- E. Knill, R. Laflamme, *Theory of quantum error-correcting codes*, Phys. Rev. A **55**, 900
  (1997), doi 10.1103/PhysRevA.55.900
-/

@[expose] public section

open Finset InnerProductSpace
open scoped InnerProductSpace TensorProduct ComplexConjugate

namespace PhysicsMath.QuantumMechanics.QuantumCodes

open Foundations MixedStates MixedStates.DensityOperator Entropy

variable {ρ α β γ : Type*} [Fintype ρ] [Fintype α] [Fintype β] [Fintype γ]

/-- The basis of the four parts. -/
private noncomputable def fourBasis (ρ α β γ : Type*) [Fintype ρ] [Fintype α] [Fintype β]
    [Fintype γ] : OrthonormalBasis ((ρ × α) × (β × γ)) ℂ
      ((EuclideanSpace ℂ ρ ⊗[ℂ] EuclideanSpace ℂ α)
        ⊗[ℂ] (EuclideanSpace ℂ β ⊗[ℂ] EuclideanSpace ℂ γ)) :=
  ((EuclideanSpace.basisFun ρ ℂ).tensorProduct (EuclideanSpace.basisFun α ℂ)).tensorProduct
    ((EuclideanSpace.basisFun β ℂ).tensorProduct (EuclideanSpace.basisFun γ ℂ))

/-- The pure state of the four parts with the amplitudes `f r a b c`. -/
private noncomputable def fourState (f : ρ → α → β → γ → ℂ)
    (hf : ∑ x : (ρ × α) × (β × γ), ‖f x.1.1 x.1.2 x.2.1 x.2.2‖ ^ 2 = 1) :
    State ((EuclideanSpace ℂ ρ ⊗[ℂ] EuclideanSpace ℂ α)
        ⊗[ℂ] (EuclideanSpace ℂ β ⊗[ℂ] EuclideanSpace ℂ γ)) :=
  ⟨(fourBasis ρ α β γ).repr.symm (WithLp.toLp 2 fun x => f x.1.1 x.1.2 x.2.1 x.2.2), by
    rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_eq, hf, Real.sqrt_one]⟩

private theorem inner_fourState (f : ρ → α → β → γ → ℂ) (hf) (x : (ρ × α) × (β × γ)) :
    ⟪fourBasis ρ α β γ x, (fourState f hf).vec⟫_ℂ = f x.1.1 x.1.2 x.2.1 x.2.2 := by
  rw [← OrthonormalBasis.repr_apply_apply, fourState, LinearIsometryEquiv.apply_symm_apply]

/-- The matrix elements of the second reduced state, in any basis of the first part. -/
private theorem inner_reducedSnd_eq {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] [CompleteSpace K] (σ : DensityOperator (H ⊗[ℂ] K)) {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℂ H) (v w : K) :
    ⟪v, σ.reducedSnd.op w⟫_ℂ = ∑ k, ⟪b k ⊗ₜ[ℂ] v, σ.op (b k ⊗ₜ[ℂ] w)⟫_ℂ := by
  rw [← reducedFst_unitaryTransform_comm, inner_reducedFst _ b]
  refine sum_congr rfl fun k _ => ?_
  rw [unitaryTransform_apply,
    ← LinearIsometryEquiv.inner_map_map (TensorProduct.commIsometry ℂ H K).symm,
    LinearIsometryEquiv.symm_apply_apply]
  rfl

/-- Operators with the same matrix elements in an orthonormal basis are equal. -/
private theorem op_ext_inner {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype ι] (b : OrthonormalBasis ι ℂ H) {S T : H →L[ℂ] H}
    (h : ∀ i j, ⟪b i, S (b j)⟫_ℂ = ⟪b i, T (b j)⟫_ℂ) : S = T := by
  refine op_eq_of_apply b fun j => ?_
  rw [← b.sum_repr' (S (b j)), ← b.sum_repr' (T (b j))]
  simp only [h]

variable (f : ρ → α → β → γ → ℂ)
  (hf : ∑ x : (ρ × α) × (β × γ), ‖f x.1.1 x.1.2 x.2.1 x.2.2‖ ^ 2 = 1)

/-- The state of the reference and `A`. -/
private noncomputable def partRA :
    DensityOperator (EuclideanSpace ℂ ρ ⊗[ℂ] EuclideanSpace ℂ α) :=
  (ofState (fourState f hf)).reducedFst

/-- The state of `B` and `C`. -/
private noncomputable def partBC :
    DensityOperator (EuclideanSpace ℂ β ⊗[ℂ] EuclideanSpace ℂ γ) :=
  (ofState (fourState f hf)).reducedSnd

private theorem inner_partRA (r r' : ρ) (a a' : α) :
    ⟪EuclideanSpace.basisFun ρ ℂ r ⊗ₜ[ℂ] EuclideanSpace.basisFun α ℂ a,
        (partRA f hf).op
          (EuclideanSpace.basisFun ρ ℂ r' ⊗ₜ[ℂ] EuclideanSpace.basisFun α ℂ a')⟫_ℂ
      = ∑ x : β × γ, f r a x.1 x.2 * conj (f r' a' x.1 x.2) := by
  rw [partRA, inner_reducedFst _ ((EuclideanSpace.basisFun β ℂ).tensorProduct
    (EuclideanSpace.basisFun γ ℂ))]
  refine sum_congr rfl fun x _ => ?_
  have h : ∀ (r : ρ) (a : α), ⟪(EuclideanSpace.basisFun ρ ℂ r ⊗ₜ[ℂ] EuclideanSpace.basisFun α ℂ a)
      ⊗ₜ[ℂ] ((EuclideanSpace.basisFun β ℂ).tensorProduct (EuclideanSpace.basisFun γ ℂ)) x,
      (fourState f hf).vec⟫_ℂ = f r a x.1 x.2 := fun r a => by
    have h' := inner_fourState f hf ((r, a), x)
    rwa [fourBasis, OrthonormalBasis.tensorProduct_apply,
      OrthonormalBasis.tensorProduct_apply] at h'
  change ⟪_, rankOne ℂ (fourState f hf).vec (fourState f hf).vec _⟫_ℂ = _
  rw [rankOne_apply, inner_smul_right, ← inner_conj_symm (fourState f hf).vec, h, h, mul_comm]

private theorem inner_partBC (b b' : β) (c c' : γ) :
    ⟪EuclideanSpace.basisFun β ℂ b ⊗ₜ[ℂ] EuclideanSpace.basisFun γ ℂ c,
        (partBC f hf).op
          (EuclideanSpace.basisFun β ℂ b' ⊗ₜ[ℂ] EuclideanSpace.basisFun γ ℂ c')⟫_ℂ
      = ∑ x : ρ × α, f x.1 x.2 b c * conj (f x.1 x.2 b' c') := by
  rw [partBC, inner_reducedSnd_eq _ ((EuclideanSpace.basisFun ρ ℂ).tensorProduct
    (EuclideanSpace.basisFun α ℂ))]
  refine sum_congr rfl fun x _ => ?_
  have h : ∀ (b : β) (c : γ), ⟪((EuclideanSpace.basisFun ρ ℂ).tensorProduct
      (EuclideanSpace.basisFun α ℂ)) x ⊗ₜ[ℂ] (EuclideanSpace.basisFun β ℂ b
        ⊗ₜ[ℂ] EuclideanSpace.basisFun γ ℂ c), (fourState f hf).vec⟫_ℂ
      = f x.1 x.2 b c := fun b c => by
    have h' := inner_fourState f hf (x, (b, c))
    rwa [fourBasis, OrthonormalBasis.tensorProduct_apply,
      OrthonormalBasis.tensorProduct_apply (EuclideanSpace.basisFun β ℂ)] at h'
  change ⟪_, rankOne ℂ (fourState f hf).vec (fourState f hf).vec _⟫_ℂ = _
  rw [rankOne_apply, inner_smul_right, ← inner_conj_symm (fourState f hf).vec, h, h, mul_comm]

private theorem inner_partA (a a' : α) :
    ⟪EuclideanSpace.basisFun α ℂ a,
        (partRA f hf).reducedSnd.op (EuclideanSpace.basisFun α ℂ a')⟫_ℂ
      = ∑ r, ∑ x : β × γ, f r a x.1 x.2 * conj (f r a' x.1 x.2) := by
  rw [inner_reducedSnd_eq _ (EuclideanSpace.basisFun ρ ℂ)]
  simp only [inner_partRA]

private theorem inner_partB (b b' : β) :
    ⟪EuclideanSpace.basisFun β ℂ b,
        (partBC f hf).reducedFst.op (EuclideanSpace.basisFun β ℂ b')⟫_ℂ
      = ∑ c, ∑ x : ρ × α, f x.1 x.2 b c * conj (f x.1 x.2 b' c) := by
  rw [inner_reducedFst _ (EuclideanSpace.basisFun γ ℂ)]
  simp only [inner_partBC]

private theorem inner_partC (c c' : γ) :
    ⟪EuclideanSpace.basisFun γ ℂ c,
        (partBC f hf).reducedSnd.op (EuclideanSpace.basisFun γ ℂ c')⟫_ℂ
      = ∑ b, ∑ x : ρ × α, f x.1 x.2 b c * conj (f x.1 x.2 b c') := by
  rw [inner_reducedSnd_eq _ (EuclideanSpace.basisFun β ℂ)]
  simp only [inner_partBC]

/-- One half of the argument: `log |R| + S(A) ≤ S(B) + S(C)`. -/
private theorem log_card_add_le [Nonempty ρ] [DecidableEq ρ] {σ : α → α → ℂ}
    (hA : ∀ r r' a a', ∑ x : β × γ, f r a x.1 x.2 * conj (f r' a' x.1 x.2)
      = if r = r' then σ a a' else 0) :
    Real.log (Fintype.card ρ) + vonNeumannEntropy (partRA f hf).reducedSnd
      ≤ vonNeumannEntropy (partBC f hf).reducedFst
        + vonNeumannEntropy (partBC f hf).reducedSnd := by
  set eR := EuclideanSpace.basisFun ρ ℂ with heR
  set eA := EuclideanSpace.basisFun α ℂ with heA
  set K : ℂ := (Fintype.card ρ : ℂ) with hK
  have hK0 : K ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  -- the reference alone is maximally mixed
  have hR : ∀ r r', ⟪eR r, (partRA f hf).reducedFst.op (eR r')⟫_ℂ
      = if r = r' then ∑ a, σ a a else 0 := fun r r' => by
    rw [inner_reducedFst _ eA]
    simp only [heR, heA, inner_partRA, hA]
    split_ifs
    · rfl
    · exact sum_const_zero
  have htr : K * ∑ a, σ a a = 1 := by
    have h := (partRA f hf).reducedFst.tr_op
    rw [tr_eq_sum_inner eR] at h
    simpa only [hR, ite_true, sum_const, card_univ, nsmul_eq_mul] using h
  have hmixed : (partRA f hf).reducedFst.op = K⁻¹ • 1 := by
    refine op_ext_inner eR fun r r' => ?_
    rw [hR, _root_.smul_apply, one_apply_eq_self, inner_smul_right, eR.inner_eq_ite, mul_ite,
      mul_one, mul_zero, eq_inv_of_mul_eq_one_right htr]
  have hSR : vonNeumannEntropy (partRA f hf).reducedFst = Real.log (Fintype.card ρ) := by
    have h := (vonNeumannEntropy_eq_log_finrank_iff (partRA f hf).reducedFst).2
      (by rwa [finrank_euclideanSpace])
    rwa [finrank_euclideanSpace] at h
  -- the reference and `A` are independent
  have hprod : partRA f hf = tprod (partRA f hf).reducedFst (partRA f hf).reducedSnd := by
    refine DensityOperator.ext (op_ext_inner (eR.tensorProduct eA) fun i j => ?_)
    obtain ⟨r, a⟩ := i
    obtain ⟨r', a'⟩ := j
    rw [tprod_op, OrthonormalBasis.tensorProduct_apply, OrthonormalBasis.tensorProduct_apply,
      TensorProduct.mapL_tmul, TensorProduct.inner_tmul, hR]
    simp only [heR, heA, inner_partRA, inner_partA, hA, ite_true, sum_const, card_univ,
      nsmul_eq_mul]
    rw [ite_mul, zero_mul, ← mul_assoc, mul_comm (∑ a, σ a a), ← hK, htr, one_mul]
  have h1 : vonNeumannEntropy (partRA f hf)
      = vonNeumannEntropy (partRA f hf).reducedFst
        + vonNeumannEntropy (partRA f hf).reducedSnd := by
    conv_lhs => rw [hprod]
    exact vonNeumannEntropy_tprod _ _
  have h2 : vonNeumannEntropy (partRA f hf) = vonNeumannEntropy (partBC f hf) :=
    vonNeumannEntropy_reducedFst_eq_reducedSnd (fourState f hf)
  rw [← hSR, ← h1, h2]
  exact vonNeumannEntropy_le_add _

/-- **A reference that is decoupled from two parts**: in a pure state of `R`, `A`, `B`, `C` with
the amplitudes `f r a b c`, if `ρ_RA = 1_R ⊗ σ` and `ρ_RB = 1_R ⊗ τ`, then `dim R ≤ dim C`. -/
theorem card_le_of_decoupled [DecidableEq ρ]
    (hf : ∑ x : (ρ × α) × (β × γ), ‖f x.1.1 x.1.2 x.2.1 x.2.2‖ ^ 2 = 1)
    {σ : α → α → ℂ} {τ : β → β → ℂ}
    (hA : ∀ r r' a a', ∑ x : β × γ, f r a x.1 x.2 * conj (f r' a' x.1 x.2)
      = if r = r' then σ a a' else 0)
    (hB : ∀ r r' b b', ∑ x : α × γ, f r x.1 b x.2 * conj (f r' x.1 b' x.2)
      = if r = r' then τ b b' else 0) :
    Fintype.card ρ ≤ Fintype.card γ := by
  rcases isEmpty_or_nonempty ρ with h | h
  · rw [Fintype.card_eq_zero]
    exact Nat.zero_le _
  -- the same state with `A` and `B` exchanged
  set g : ρ → β → α → γ → ℂ := fun r b a c => f r a b c with hg
  have hsum : ∀ h : ρ → α → β → γ → ℂ, ∑ x : (ρ × α) × (β × γ), ‖h x.1.1 x.1.2 x.2.1 x.2.2‖ ^ 2
      = ∑ r, ∑ a, ∑ b, ∑ c, ‖h r a b c‖ ^ 2 := fun h => by
    simp only [Fintype.sum_prod_type]
  have hg1 : ∑ x : (ρ × β) × (α × γ), ‖g x.1.1 x.1.2 x.2.1 x.2.2‖ ^ 2 = 1 := by
    rw [← hf, hsum]
    simp only [Fintype.sum_prod_type]
    exact sum_congr rfl fun r _ => sum_comm
  have h1 := log_card_add_le f hf hA
  have h2 := log_card_add_le g hg1 hB
  have hAB : (partBC g hg1).reducedFst = (partRA f hf).reducedSnd := by
    refine DensityOperator.ext (op_ext_inner (EuclideanSpace.basisFun α ℂ) fun a a' => ?_)
    rw [inner_partB, inner_partA]
    simp only [hg, Fintype.sum_prod_type]
    rw [sum_comm]
    exact sum_congr rfl fun r _ => sum_comm
  have hBA : (partRA g hg1).reducedSnd = (partBC f hf).reducedFst := by
    refine DensityOperator.ext (op_ext_inner (EuclideanSpace.basisFun β ℂ) fun b b' => ?_)
    rw [inner_partA, inner_partB]
    simp only [hg, Fintype.sum_prod_type]
    rw [sum_congr rfl fun r _ => sum_comm, sum_comm]
  have hCC : (partBC g hg1).reducedSnd = (partBC f hf).reducedSnd := by
    refine DensityOperator.ext (op_ext_inner (EuclideanSpace.basisFun γ ℂ) fun c c' => ?_)
    rw [inner_partC, inner_partC]
    simp only [hg, Fintype.sum_prod_type]
    rw [sum_comm, sum_congr rfl fun r _ => sum_comm, sum_comm]
  rw [hAB, hBA, hCC] at h2
  have hC := vonNeumannEntropy_le_log_finrank (partBC f hf).reducedSnd
  rw [finrank_euclideanSpace] at hC
  have hpos : 0 < Fintype.card γ := by
    have := finrank_pos_of_densityOperator (partBC f hf).reducedSnd
    rwa [finrank_euclideanSpace] at this
  have hlog : Real.log (Fintype.card ρ) ≤ Real.log (Fintype.card γ) := by linarith
  exact_mod_cast (Real.log_le_log_iff (Nat.cast_pos.2 Fintype.card_pos)
    (Nat.cast_pos.2 hpos)).1 hlog

end PhysicsMath.QuantumMechanics.QuantumCodes
