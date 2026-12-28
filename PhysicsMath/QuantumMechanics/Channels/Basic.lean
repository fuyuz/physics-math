module

public import PhysicsMath.QuantumMechanics.MixedStates.PartialTrace

/-!
# Linear maps on operators, and product states

The vocabulary for changes of quantum states: linear maps from the operators on `H` to the
operators on `K`, positivity and trace preservation of such maps, their action `Φ ⊗ id` on one part
of a larger system, and product density operators. This file contains only definitions and their
algebraic properties; the physical assumptions are in
`PhysicsMath.QuantumMechanics.Channels.Postulates`.

## Main definitions
- `Op H`: the operators on `H`; `SuperOp H K`: the linear maps `Op H → Op K`
- `IsPositiveMap Φ`, `IsTracePreserving Φ`
- `ampl E Φ`: the map `Φ ⊗ id` on the operators on `H ⊗ E`
- `IsCompletelyPositive Φ`: `Φ ⊗ id` is positive for every finite-dimensional ancilla
- `DensityOperator.tmul ρ σ`: the product state `ρ ⊗ σ`

## Main results
- `span_densityOperator`: density operators span all operators
- `ampl_mapL`: `(Φ ⊗ id) (A ⊗ B) = Φ A ⊗ B`
- `superOp_tensor_ext`: a linear map on the operators on `H ⊗ E` is determined by its values on
  product states

## Not covered
Infinite-dimensional spaces.

## References
- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, §8.2
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct ComplexOrder

namespace PhysicsMath.QuantumMechanics.Channels

open Foundations Composite MixedStates MixedStates.DensityOperator InnerProductSpace

/-- The operators on `H`. -/
abbrev Op (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H

/-- The linear maps from the operators on `H` to the operators on `K`. -/
abbrev SuperOp (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] := Op H →ₗ[ℂ] Op K

/-- The `n`-dimensional Hilbert space `ℂⁿ`, used for ancillas and environments. Every
finite-dimensional Hilbert space is isometric to one of these. -/
abbrev Anc (n : ℕ) := EuclideanSpace ℂ (Fin n)

variable {H K E : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  [CompleteSpace K]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

/-- A positive map sends positive operators to positive operators. -/
def IsPositiveMap (Φ : SuperOp H K) : Prop := ∀ X : Op H, X.IsPositive → (Φ X).IsPositive

/-- A trace-preserving map keeps the total probability. -/
def IsTracePreserving (Φ : SuperOp H K) : Prop := ∀ X : Op H, tr (Φ X) = tr X

/-! ### Rank-one operators -/

omit [FiniteDimensional ℂ H] [CompleteSpace H] [FiniteDimensional ℂ E] [CompleteSpace E] in
/-- `|x⟩⟨y| ⊗ |z⟩⟨w| = |x ⊗ z⟩⟨y ⊗ w|`. -/
theorem mapL_rankOne (x y : H) (z w : E) :
    TensorProduct.mapL (rankOne ℂ x y) (rankOne ℂ z w)
      = rankOne ℂ (x ⊗ₜ[ℂ] z) (y ⊗ₜ[ℂ] w) := by
  refine ContinuousLinearMap.coe_inj.mp (TensorProduct.ext' fun a b => ?_)
  simp [rankOne_apply, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, mul_comm]

omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ K] [CompleteSpace H] [CompleteSpace K] in
/-- Every operator is a sum of rank-one operators. -/
theorem sum_rankOne_apply {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H) (T : H →L[ℂ] K) :
    ∑ i, rankOne ℂ (T (b i)) (b i) = T := by
  refine ContinuousLinearMap.ext fun x => ?_
  conv_rhs => rw [← b.sum_repr' x]
  simp [rankOne_apply]

omit [CompleteSpace H] in
/-- A subspace of operators that contains every `|v⟩⟨v|` contains every operator. -/
theorem eq_top_of_rankOne_mem {S : Submodule ℂ (Op H)} (h : ∀ v : H, rankOne ℂ v v ∈ S) :
    S = ⊤ := by
  have hxy : ∀ x y : H, rankOne ℂ x y ∈ S := fun x y => by
    have pol : (4 : ℂ) • rankOne ℂ x y
        = rankOne ℂ (x + y) (x + y) - rankOne ℂ (x - y) (x - y)
          + Complex.I • rankOne ℂ (x + Complex.I • y) (x + Complex.I • y)
          - Complex.I • rankOne ℂ (x - Complex.I • y) (x - Complex.I • y) := by
      refine ContinuousLinearMap.ext fun v => ?_
      simp only [_root_.smul_apply, _root_.sub_apply, _root_.add_apply,
        rankOne_apply, inner_add_left, inner_sub_left, inner_smul_left, Complex.conj_I]
      match_scalars
      · ring_nf
        simp only [Complex.I_sq]
        ring
      · ring_nf
        simp only [Complex.I_sq]
        ring
    have h4 : (4 : ℂ) • rankOne ℂ x y ∈ S := by
      rw [pol]
      exact S.sub_mem (S.add_mem (S.sub_mem (h _) (h _)) (S.smul_mem _ (h _)))
        (S.smul_mem _ (h _))
    have := S.smul_mem (4 : ℂ)⁻¹ h4
    rwa [inv_smul_smul₀ four_ne_zero] at this
  refine Submodule.eq_top_iff'.mpr fun T => ?_
  rw [← sum_rankOne_apply (stdOrthonormalBasis ℂ H) T]
  exact S.sum_mem fun i _ => hxy _ _

omit [CompleteSpace H] in
/-- **Density operators span all operators.** -/
theorem span_densityOperator :
    Submodule.span ℂ (Set.range (DensityOperator.op : DensityOperator H → Op H)) = ⊤ := by
  refine eq_top_of_rankOne_mem fun v => ?_
  by_cases hv : v = 0
  · simp [hv]
  have hn : (‖v‖ : ℂ) ≠ 0 := by simpa using hv
  let ψ : State H := ⟨(‖v‖ : ℂ)⁻¹ • v, by
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (by simpa using hv)]⟩
  have h : rankOne ℂ v v = ((‖v‖ : ℂ) * ‖v‖) • (ofState ψ).op := by
    have hv' : v = (‖v‖ : ℂ) • ψ.vec := by
      simp [ψ, smul_smul, hn]
    refine ContinuousLinearMap.ext fun x => ?_
    conv_lhs => rw [hv']
    simp only [ofState, _root_.smul_apply, rankOne_apply, inner_smul_left, Complex.conj_ofReal,
      smul_smul]
    congr 1
    ring
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

omit [CompleteSpace H] in
/-- Linear maps that agree on all density operators are equal. -/
theorem ext_densityOperator {M : Type*} [AddCommMonoid M] [Module ℂ M] {L L' : Op H →ₗ[ℂ] M}
    (h : ∀ ρ : DensityOperator H, L ρ.op = L' ρ.op) : L = L' :=
  LinearMap.ext_on_range span_densityOperator h

/-! ### Product states -/

omit [CompleteSpace H] [CompleteSpace E] in
/-- The product state `ρ ⊗ σ`: two independently prepared systems. -/
noncomputable def _root_.PhysicsMath.QuantumMechanics.MixedStates.DensityOperator.tmul
    (ρ : DensityOperator H) (σ : DensityOperator E) : DensityOperator (H ⊗[ℂ] E) where
  op := TensorProduct.mapL ρ.op σ.op
  isPositive := by
    have := FiniteDimensional.completeSpace ℂ H
    have := FiniteDimensional.completeSpace ℂ E
    obtain ⟨m, u, hu⟩ := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp ρ.isPositive
    obtain ⟨n, v, hv⟩ := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp σ.isPositive
    have h : TensorProduct.mapL ρ.op σ.op
        = ∑ i, ∑ j, rankOne ℂ (u i ⊗ₜ[ℂ] v j) (u i ⊗ₜ[ℂ] v j) := by
      simp only [← mapL_rankOne]
      rw [hu, hv]
      refine ContinuousLinearMap.coe_inj.mp (TensorProduct.ext' fun x y => ?_)
      simp only [ContinuousLinearMap.coe_coe, TensorProduct.mapL_tmul, _root_.sum_apply,
        TensorProduct.sum_tmul, TensorProduct.tmul_sum]
      exact Finset.sum_comm
    rw [h]
    exact ContinuousLinearMap.isPositive_sum _ fun i _ =>
      ContinuousLinearMap.isPositive_sum _ fun j _ => isPositive_rankOne_self _
  tr_op := by
    have h : tr (TensorProduct.mapL ρ.op σ.op) = tr ρ.op * tr σ.op :=
      by
        have hm : (TensorProduct.mapL ρ.op σ.op : H ⊗[ℂ] E →ₗ[ℂ] H ⊗[ℂ] E)
            = TensorProduct.map (ρ.op : H →ₗ[ℂ] H) (σ.op : E →ₗ[ℂ] E) :=
          TensorProduct.ext' fun x y => by simp
        rw [tr, hm]
        exact LinearMap.trace_tensorProduct' _ _
    rw [h, ρ.tr_op, σ.tr_op, mul_one]

/-! ### Acting on one part of a larger system -/

omit [CompleteSpace E] in
/-- `(· ⊗ b)† (A ⊗ B) (· ⊗ c) = ⟨b, B c⟩ A`. -/
theorem adjoint_tmulRight_mapL_tmulRight (A : Op H) (B : Op E) (b c : E) :
    (tmulRight b).adjoint ∘L TensorProduct.mapL A B ∘L tmulRight c = ⟪b, B c⟫_ℂ • A := by
  refine ContinuousLinearMap.ext fun x => ?_
  change (tmulRight b).adjoint (TensorProduct.mapL A B (x ⊗ₜ c)) = ⟪b, B c⟫_ℂ • A x
  rw [TensorProduct.mapL_tmul, adjoint_tmulRight_tmul]

omit [CompleteSpace E] in
/-- `(· ⊗ b) A (· ⊗ c)† = A ⊗ |b⟩⟨c|`. -/
theorem tmulRight_comp_adjoint (A : Op H) (b c : E) :
    tmulRight b ∘L A ∘L (tmulRight c).adjoint = TensorProduct.mapL A (rankOne ℂ b c) := by
  refine ContinuousLinearMap.coe_inj.mp (TensorProduct.ext' fun x y => ?_)
  change tmulRight b (A ((tmulRight (H₁ := H) c).adjoint (x ⊗ₜ y)))
    = TensorProduct.mapL A (rankOne ℂ b c) (x ⊗ₜ y)
  rw [adjoint_tmulRight_tmul, map_smul, map_smul, TensorProduct.mapL_tmul, rankOne_apply,
    TensorProduct.tmul_smul]
  rfl

omit [CompleteSpace E] in
/-- An operator on `H ⊗ E` is the sum of its blocks `X i j`, each tensored with `|bᵢ⟩⟨bⱼ|`. -/
theorem sum_mapL_block {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E)
    (X : Op (H ⊗[ℂ] E)) :
    ∑ i, ∑ j, TensorProduct.mapL ((tmulRight (b i)).adjoint ∘L X ∘L tmulRight (b j))
      (rankOne ℂ (b i) (b j)) = X := by
  have h1 : ∑ i, tmulRight (b i) ∘L (tmulRight (H₁ := H) (b i)).adjoint = 1 := by
    have h := sum_tmulRight_conj b (1 : Op H)
    rwa [ContinuousLinearMap.rTensor_one] at h
  have h : ∀ i j, TensorProduct.mapL ((tmulRight (b i)).adjoint ∘L X ∘L tmulRight (b j))
      (rankOne ℂ (b i) (b j))
      = (tmulRight (b i) ∘L (tmulRight (b i)).adjoint) * X
        * (tmulRight (b j) ∘L (tmulRight (b j)).adjoint) := fun i j => by
    rw [← tmulRight_comp_adjoint]
    rfl
  simp only [h, ← Finset.mul_sum, ← Finset.sum_mul, h1, one_mul, mul_one]

/-- The map `Φ ⊗ id` on the operators on `H ⊗ E`: `Φ` acts on the first part, and the second part
is left alone. It is defined block by block in a basis of `E`; `ampl_mapL` shows that the result
does not depend on the basis. -/
noncomputable def ampl (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (Φ : SuperOp H K) :
    SuperOp (H ⊗[ℂ] E) (K ⊗[ℂ] E) where
  toFun X := ∑ i, ∑ j, tmulRight (stdOrthonormalBasis ℂ E i) ∘L
    Φ ((tmulRight (stdOrthonormalBasis ℂ E i)).adjoint ∘L X ∘L
      tmulRight (stdOrthonormalBasis ℂ E j)) ∘L
    (tmulRight (stdOrthonormalBasis ℂ E j)).adjoint
  map_add' X Y := by
    simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, map_add,
      Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, map_smul,
      RingHom.id_apply, Finset.smul_sum]

omit [CompleteSpace E] in
/-- **`(Φ ⊗ id) (A ⊗ B) = Φ A ⊗ B`.** -/
theorem ampl_mapL (Φ : SuperOp H K) (A : Op H) (B : Op E) :
    ampl E Φ (TensorProduct.mapL A B) = TensorProduct.mapL (Φ A) B := by
  set b := stdOrthonormalBasis ℂ E with hb
  have hB : ∑ i, ∑ j, ⟪b i, B (b j)⟫_ℂ • rankOne ℂ (b i) (b j) = B := by
    rw [Finset.sum_comm]
    conv_rhs => rw [← sum_rankOne_apply b B]
    refine Finset.sum_congr rfl fun j _ => ContinuousLinearMap.ext fun x => ?_
    conv_rhs => rw [rankOne_apply, ← b.sum_repr' (B (b j)), Finset.smul_sum]
    simp only [_root_.sum_apply, _root_.smul_apply, rankOne_apply]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  change ∑ i, ∑ j, tmulRight (b i) ∘L
    Φ ((tmulRight (b i)).adjoint ∘L TensorProduct.mapL A B ∘L tmulRight (b j)) ∘L
    (tmulRight (b j)).adjoint = _
  simp only [adjoint_tmulRight_mapL_tmulRight, map_smul, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul, tmulRight_comp_adjoint]
  conv_rhs => rw [← hB]
  refine ContinuousLinearMap.coe_inj.mp (TensorProduct.ext' fun x y => ?_)
  simp only [ContinuousLinearMap.coe_coe, _root_.sum_apply, _root_.smul_apply,
    TensorProduct.mapL_tmul, TensorProduct.tmul_sum, TensorProduct.tmul_smul]

omit [CompleteSpace E] in
/-- Linear maps on the operators on `H ⊗ E` that agree on all `A ⊗ B` are equal. -/
theorem superOp_mapL_ext {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {L L' : Op (H ⊗[ℂ] E) →ₗ[ℂ] M}
    (h : ∀ (A : Op H) (B : Op E), L (TensorProduct.mapL A B) = L' (TensorProduct.mapL A B)) :
    L = L' := by
  refine LinearMap.ext fun X => ?_
  rw [← sum_mapL_block (stdOrthonormalBasis ℂ E) X]
  simp only [map_sum, h]

omit [CompleteSpace H] [CompleteSpace E] in
/-- The product with a fixed state respects mixtures. -/
theorem _root_.PhysicsMath.QuantumMechanics.MixedStates.DensityOperator.mix_tmul {κ : Type*}
    [Fintype κ] (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1) (ρ : κ → DensityOperator H)
    (σ : DensityOperator E) :
    (mix w hw hsum ρ).tmul σ = mix w hw hsum fun k => (ρ k).tmul σ := by
  refine DensityOperator.ext (ContinuousLinearMap.coe_inj.mp (TensorProduct.ext' fun x y => ?_))
  simp only [DensityOperator.tmul, mix, ContinuousLinearMap.coe_coe, TensorProduct.mapL_tmul,
    _root_.sum_apply, _root_.smul_apply, TensorProduct.sum_tmul, TensorProduct.smul_tmul']

omit [CompleteSpace E] in
/-- **A linear map on the operators on `H ⊗ E` is determined by its values on product states.** -/
theorem superOp_tensor_ext {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {L L' : Op (H ⊗[ℂ] E) →ₗ[ℂ] M}
    (h : ∀ (ρ : DensityOperator H) (σ : DensityOperator E), L (ρ.tmul σ).op = L' (ρ.tmul σ).op) :
    L = L' := by
  refine superOp_mapL_ext fun A B => ?_
  let m : Op H →ₗ[ℂ] Op E →ₗ[ℂ] Op (H ⊗[ℂ] E) :=
    LinearMap.mk₂ ℂ (fun A B => TensorProduct.mapL A B)
      (fun _ _ _ => TensorProduct.mapL_add_left _ _ _)
      (fun _ _ _ => TensorProduct.mapL_smul_left _ _ _)
      (fun _ _ _ => TensorProduct.mapL_add_right _ _ _)
      (fun _ _ _ => TensorProduct.mapL_smul_right _ _ _)
  have key : m.compr₂ L = m.compr₂ L' :=
    ext_densityOperator fun ρ => ext_densityOperator fun σ => h ρ σ
  exact LinearMap.congr_fun₂ key A B

/-- **Complete positivity** of a linear map: `Φ ⊗ id` is positive for every finite-dimensional
ancilla. -/
def IsCompletelyPositive (Φ : SuperOp H K) : Prop := ∀ n : ℕ, IsPositiveMap (ampl (Anc n) Φ)

/-- A quantum channel: a completely positive trace-preserving linear map. -/
structure IsChannel (Φ : SuperOp H K) : Prop where
  /-- `Φ ⊗ id` is positive for every ancilla. -/
  completelyPositive : IsCompletelyPositive Φ
  /-- `Φ` keeps the trace. -/
  tracePreserving : IsTracePreserving Φ

end PhysicsMath.QuantumMechanics.Channels
