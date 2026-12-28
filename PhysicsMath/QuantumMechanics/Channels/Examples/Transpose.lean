module

public import PhysicsMath.QuantumMechanics.Channels.Kraus
public import PhysicsMath.QuantumMechanics.Composite.Examples.BellState

/-!
# The transpose: complete positivity is an independent assumption

The transpose `X ↦ Xᵀ` in an orthonormal basis is positive and preserves the trace, so it maps
density operators to density operators and respects mixtures. Applied to one half of an entangled
pair it produces an operator with a negative expectation value. Hence it is not a physical
operation: the second postulate does not follow from the first.

The same map detects entanglement (Peres criterion): for a mixture of product states the partial
transpose is still positive, for the Bell state it is not.

## Main definitions
- `transposeMap b`: the transpose in the basis `b`
- `IsSeparable ρ`: `ρ` is a mixture of product states

## Main results
- `respectsMixtures_transpose`: the transpose satisfies the first postulate
- `not_isPhysicalOperation_transpose`: it is not a physical operation
- `IsSeparable.isPositive_partialTranspose`: **Peres criterion**
- `not_isSeparable_bell`: the Bell state is not a mixture of product states

## References
- A. Peres, Phys. Rev. Lett. 77, 1413 (1996)
- M. Horodecki, P. Horodecki, R. Horodecki, Phys. Lett. A 223, 1 (1996)
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct ComplexOrder ComplexConjugate

namespace PhysicsMath.QuantumMechanics.Channels

open Foundations Foundations.SpinHalf Composite MixedStates MixedStates.DensityOperator
  InnerProductSpace

variable {H E : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]
variable {ι : Type*} [Fintype ι]

/-- The transpose in the orthonormal basis `b`: `|bᵢ⟩⟨bⱼ| ↦ |bⱼ⟩⟨bᵢ|`. -/
noncomputable def transposeMap (b : OrthonormalBasis ι ℂ H) : SuperOp H H where
  toFun X := ∑ i, ∑ j, ⟪b i, X (b j)⟫_ℂ • rankOne ℂ (b j) (b i)
  map_add' X Y := by
    simp only [_root_.add_apply, inner_add_right, add_smul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [_root_.smul_apply, inner_smul_right, mul_smul, Finset.smul_sum,
      RingHom.id_apply]

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
/-- The matrix elements of the transpose: `⟨v, Xᵀ v⟩ = ⟨v̄, X v̄⟩`, where `v̄` has the complex
conjugate components. -/
theorem inner_transposeMap (b : OrthonormalBasis ι ℂ H) (X : Op H) (v : H) :
    ⟪v, transposeMap b X v⟫_ℂ
      = ⟪∑ i, conj ⟪b i, v⟫_ℂ • b i, X (∑ j, conj ⟪b j, v⟫_ℂ • b j)⟫_ℂ := by
  change ⟪v, (∑ i, ∑ j, ⟪b i, X (b j)⟫_ℂ • rankOne ℂ (b j) (b i)) v⟫_ℂ = _
  simp only [_root_.sum_apply, _root_.smul_apply, rankOne_apply, inner_sum, sum_inner,
    inner_smul_right, inner_smul_left, map_sum, map_smul, Complex.conj_conj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← inner_conj_symm v (b j)]
  ring

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
/-- The transpose is positive. -/
theorem isPositiveMap_transpose (b : OrthonormalBasis ι ℂ H) : IsPositiveMap (transposeMap b) := by
  intro X hX
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro v
  have h : ⟪transposeMap b X v, v⟫_ℂ
      = ⟪X (∑ j, conj ⟪b j, v⟫_ℂ • b j), ∑ i, conj ⟪b i, v⟫_ℂ • b i⟫_ℂ := by
    rw [← inner_conj_symm, inner_transposeMap, inner_conj_symm]
  rw [h]
  exact (ContinuousLinearMap.isPositive_iff_complex X).mp hX _

omit [CompleteSpace H] in
/-- The transpose preserves the trace. -/
theorem isTracePreserving_transpose (b : OrthonormalBasis ι ℂ H) :
    IsTracePreserving (transposeMap b) := by
  classical
  intro X
  change tr (∑ i, ∑ j, ⟪b i, X (b j)⟫_ℂ • rankOne ℂ (b j) (b i)) = _
  simp only [tr_sum, tr_smul, tr_rankOne, b.inner_eq_ite, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [tr, LinearMap.trace_eq_sum_inner _ b]
  rfl

omit [CompleteSpace H] in
/-- The transpose maps density operators to density operators and respects mixtures. -/
theorem respectsMixtures_transpose (b : OrthonormalBasis ι ℂ H) :
    RespectsMixtures
      (applyMap (transposeMap b) (isPositiveMap_transpose b) (isTracePreserving_transpose b)) :=
  respectsMixtures_applyMap _ _ _

/-! ### Separable states and the Peres criterion -/

/-- A state of a composite system is separable if it is a mixture of product states. -/
def IsSeparable (ρ : DensityOperator (H ⊗[ℂ] E)) : Prop :=
  ∃ (n : ℕ) (w : Fin n → ℝ) (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1)
    (σ : Fin n → DensityOperator H) (τ : Fin n → DensityOperator E),
    ρ = mix w hw hsum fun k => (σ k).tmul (τ k)

omit [CompleteSpace E] in
/-- **Peres criterion**: the partial transpose of a separable state is positive. -/
theorem IsSeparable.isPositive_partialTranspose {ρ : DensityOperator (H ⊗[ℂ] E)}
    (h : IsSeparable ρ) (b : OrthonormalBasis ι ℂ H) :
    (ampl E (transposeMap b) ρ.op).IsPositive := by
  obtain ⟨n, w, hw, hsum, σ, τ, rfl⟩ := h
  simp only [mix, map_sum, map_smul]
  refine ContinuousLinearMap.isPositive_sum _ fun k _ =>
    ContinuousLinearMap.IsPositive.smul_of_nonneg ?_ (Complex.zero_le_real.mpr (hw k))
  change (ampl E (transposeMap b) (TensorProduct.mapL (σ k).op (τ k).op)).IsPositive
  rw [ampl_mapL]
  exact (DensityOperator.tmul
    (applyMap (transposeMap b) (isPositiveMap_transpose b) (isTracePreserving_transpose b) (σ k))
    (τ k)).isPositive

/-! ### The Bell state -/

/-- The partial transpose of `|Φ⁺⟩⟨Φ⁺|` has the expectation value `-1` in the vector
`↑↓ - ↓↑`. -/
theorem inner_partialTranspose_bell :
    let b := EuclideanSpace.basisFun (Fin 2) ℂ
    ⟪b 0 ⊗ₜ[ℂ] b 1 - b 1 ⊗ₜ[ℂ] b 0,
      ampl Spinor (transposeMap b) (ofState bell).op (b 0 ⊗ₜ[ℂ] b 1 - b 1 ⊗ₜ[ℂ] b 0)⟫_ℂ
      = -1 := by
  intro b
  have h0 : (!₂[1, 0] : Spinor) = b 0 := by
    ext i
    fin_cases i <;> simp [b]
  have h1 : (!₂[0, 1] : Spinor) = b 1 := by
    ext i
    fin_cases i <;> simp [b]
  have hρ : (ofState bell).op = (2⁻¹ : ℂ) • ∑ i, ∑ j,
      TensorProduct.mapL (rankOne ℂ (b i) (b j)) (rankOne ℂ (b i) (b j)) := by
    have hbell : bell.vec = (√2 : ℂ)⁻¹ • ∑ i, b i ⊗ₜ[ℂ] b i := by
      change bellVec = _
      rw [bellVec, h0, h1, Fin.sum_univ_two]
    change rankOne ℂ bell.vec bell.vec = _
    simp only [hbell, mapL_rankOne, map_smul, map_smulₛₗ, map_sum, _root_.smul_apply,
      _root_.sum_apply, map_inv₀, Complex.conj_ofReal]
    simp only [Finset.smul_sum, smul_smul, inv_sqrt_two_mul_self]
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [_root_.sum_apply, _root_.smul_apply, Finset.smul_sum]
    exact Finset.sum_comm
  have hT : ∀ i j, transposeMap b (rankOne ℂ (b i) (b j)) = rankOne ℂ (b j) (b i) := by
    intro i j
    have h : ∀ k l, ⟪b k, rankOne ℂ (b i) (b j) (b l)⟫_ℂ
        = (if j = l then 1 else 0) * (if k = i then 1 else 0) := fun k l => by
      rw [rankOne_apply, inner_smul_right, b.inner_eq_ite, b.inner_eq_ite]
    change ∑ k, ∑ l, ⟪b k, rankOne ℂ (b i) (b j) (b l)⟫_ℂ • rankOne ℂ (b l) (b k) = _
    simp [-rankOne_apply, h, ite_smul]
  have hampl : ampl Spinor (transposeMap b) (ofState bell).op = (2⁻¹ : ℂ) • ∑ i, ∑ j,
      TensorProduct.mapL (rankOne ℂ (b j) (b i)) (rankOne ℂ (b i) (b j)) := by
    rw [hρ]
    refine (map_smul _ _ _).trans (congrArg _ ?_)
    refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
    exact (ampl_mapL _ _ _).trans (by rw [hT])
  rw [hampl]
  simp only [_root_.smul_apply, map_sub, inner_sub_left, inner_sub_right, Fin.sum_univ_two]
  have hs : ∀ (x y : Spinor ⊗[ℂ] Spinor) (c : ℂ), ⟪x, c • y⟫_ℂ = c * ⟪x, y⟫_ℂ :=
    fun x y c => inner_smul_right x y c
  have hb : ∀ i j k l : Fin 2, ⟪(b i : Spinor) ⊗ₜ[ℂ] (b j : Spinor), (b k : Spinor) ⊗ₜ[ℂ] b l⟫_ℂ
      = (if i = k then 1 else 0) * (if j = l then 1 else 0) := fun i j k l => by
    rw [TensorProduct.inner_tmul, b.inner_eq_ite, b.inner_eq_ite]
  norm_num
  erw [hs, hs, hs, hs, hb, hb, hb, hb]
  norm_num

/-- The partial transpose of the Bell state is not positive. -/
theorem not_isPositive_partialTranspose_bell :
    ¬ (ampl Spinor (transposeMap (EuclideanSpace.basisFun (Fin 2) ℂ))
        (ofState bell).op).IsPositive := by
  intro h
  have h0 := h.inner_nonneg_right
    (EuclideanSpace.basisFun (Fin 2) ℂ 0 ⊗ₜ[ℂ] EuclideanSpace.basisFun (Fin 2) ℂ 1
      - EuclideanSpace.basisFun (Fin 2) ℂ 1 ⊗ₜ[ℂ] EuclideanSpace.basisFun (Fin 2) ℂ 0)
  rw [inner_partialTranspose_bell] at h0
  have h1 := (Complex.le_def.mp h0).1
  norm_num at h1

/-- **The transpose of a qubit is not a physical operation**, although it maps states to states and
respects mixtures. So complete positivity does not follow from the first postulate. -/
theorem not_isPhysicalOperation_transpose :
    ¬ IsPhysicalOperation (applyMap (transposeMap (EuclideanSpace.basisFun (Fin 2) ℂ))
      (isPositiveMap_transpose _) (isTracePreserving_transpose _)) := by
  intro h
  obtain ⟨Φ, hΦ, hf⟩ := (isPhysicalOperation_iff _).mp h
  have heq : Φ = transposeMap (EuclideanSpace.basisFun (Fin 2) ℂ) :=
    ext_densityOperator fun ρ => (hf ρ).symm
  subst heq
  exact not_isPositive_partialTranspose_bell
    (hΦ.completelyPositive.isPositiveMap_ampl _ (ofState bell).isPositive)

/-- **The Bell state is not a mixture of product states.** -/
theorem not_isSeparable_bell : ¬ IsSeparable (ofState bell) :=
  fun h => not_isPositive_partialTranspose_bell (h.isPositive_partialTranspose _)

end PhysicsMath.QuantumMechanics.Channels
