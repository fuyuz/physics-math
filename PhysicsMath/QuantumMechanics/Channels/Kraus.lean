module

public import PhysicsMath.QuantumMechanics.Channels.Linearity

/-!
# Complete positivity and the Kraus form

A linear map `Φ` is completely positive exactly if `Φ X = ∑ k, V k X (V k)†` for some operators
`V k`, and it preserves the trace exactly if moreover `∑ k, (V k)† V k = 1` (Choi's theorem). To
test complete positivity it is enough to apply `Φ ⊗ id`, with an ancilla of the dimension of the
input system, to one entangled vector. Together with the postulates this gives the most general
physical operation.

## Main definitions
- `krausMap V`: the map `X ↦ ∑ k, V k X (V k)†`
- `choiVector H`: the (unnormalised) maximally entangled vector `∑ i, bᵢ ⊗ eᵢ`
- `choiOperator Φ`: `(Φ ⊗ id) |Ω⟩⟨Ω|`

## Main results
- `isCompletelyPositive_iff_choiOperator`, `isCompletelyPositive_iff_kraus`: **Choi's theorem**
- `isChannel_iff_kraus`: the Kraus form of a channel
- `isPhysicalOperation_iff`: **physical operations are exactly the channels**
- `isPhysicalOperation_iff_kraus`: every physical operation has the Kraus form

## References
- M.-D. Choi, Linear Algebra Appl. 10, 285 (1975)
- K. Kraus, *States, Effects, and Operations*, Lecture Notes in Physics 190 (1983)
- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, §8.2
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct ComplexOrder

namespace PhysicsMath.QuantumMechanics.Channels

open Foundations Composite MixedStates MixedStates.DensityOperator InnerProductSpace

variable {H K E : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  [CompleteSpace K]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]
variable {ι : Type*} [Fintype ι]

/-! ### Maps in Kraus form -/

/-- The map `X ↦ ∑ k, V k X (V k)†` with Kraus operators `V k`. -/
noncomputable def krausMap (V : ι → H →L[ℂ] K) : SuperOp H K where
  toFun X := ∑ k, V k ∘L X ∘L (V k).adjoint
  map_add' X Y := by
    simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
      Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, RingHom.id_apply,
      Finset.smul_sum]

omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ K] in
/-- The Kraus form. -/
theorem krausMap_apply (V : ι → H →L[ℂ] K) (X : Op H) :
    krausMap V X = ∑ k, V k ∘L X ∘L (V k).adjoint := rfl

omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ K] in
/-- A map in Kraus form is positive. -/
theorem isPositiveMap_krausMap (V : ι → H →L[ℂ] K) : IsPositiveMap (krausMap V) :=
  fun _ hX => ContinuousLinearMap.isPositive_sum _ fun k _ => hX.conj_adjoint (V k)

/-- `(Φ ⊗ id)` of a map in Kraus form has the Kraus operators `V k ⊗ 1`. -/
theorem ampl_krausMap (V : ι → H →L[ℂ] K) :
    ampl E (krausMap V) = krausMap (fun k => TensorProduct.mapL (V k) (1 : Op E)) := by
  refine superOp_mapL_ext fun A B => ?_
  rw [ampl_mapL, krausMap_apply, krausMap_apply]
  have h : ∀ k, TensorProduct.mapL (V k) (1 : Op E) ∘L TensorProduct.mapL A B ∘L
      (TensorProduct.mapL (V k) (1 : Op E)).adjoint
      = TensorProduct.mapL (V k ∘L A ∘L (V k).adjoint) B := fun k => by
    rw [TensorProduct.adjoint_mapL, ← TensorProduct.mapL_comp, ← TensorProduct.mapL_comp,
      show (1 : Op E).adjoint = 1 from star_one (Op E)]
    rfl
  simp only [h]
  refine ContinuousLinearMap.coe_inj.mp (TensorProduct.ext' fun x y => ?_)
  simp only [ContinuousLinearMap.coe_coe, _root_.sum_apply, TensorProduct.mapL_tmul,
    TensorProduct.sum_tmul]

/-- A map in Kraus form stays positive on one part of any larger system. -/
theorem isPositiveMap_ampl_krausMap (V : ι → H →L[ℂ] K) :
    IsPositiveMap (ampl E (krausMap V)) := by
  rw [ampl_krausMap]
  exact isPositiveMap_krausMap _

/-- A map in Kraus form is completely positive. -/
theorem isCompletelyPositive_krausMap (V : ι → H →L[ℂ] K) : IsCompletelyPositive (krausMap V) :=
  fun _ => isPositiveMap_ampl_krausMap V

/-- `Tr (Φ X) = Tr (X ∑ k, (V k)† V k)`. -/
theorem tr_krausMap (V : ι → H →L[ℂ] K) (X : Op H) :
    tr (krausMap V X) = tr ((∑ k, (V k).adjoint ∘L V k) * X) := by
  rw [krausMap_apply, tr_sum, Finset.sum_mul, tr_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := tr_adjoint_conj_mul (V k) 1 X
  rw [one_mul] at h
  exact h.symm

/-- **A map in Kraus form preserves the trace exactly if `∑ k, (V k)† V k = 1`.** -/
theorem isTracePreserving_krausMap_iff (V : ι → H →L[ℂ] K) :
    IsTracePreserving (krausMap V) ↔ ∑ k, (V k).adjoint ∘L V k = 1 := by
  constructor
  · intro h
    refine eq_of_tr_mul_eq fun A => ?_
    rw [one_mul, ← tr_krausMap, h]
  · intro h X
    rw [tr_krausMap, h, one_mul]

/-- Kraus operators with `∑ k, (V k)† V k = 1` give a channel. -/
theorem isChannel_krausMap (V : ι → H →L[ℂ] K) (hV : ∑ k, (V k).adjoint ∘L V k = 1) :
    IsChannel (krausMap V) :=
  ⟨isCompletelyPositive_krausMap V, (isTracePreserving_krausMap_iff V).mpr hV⟩

/-! ### Choi's theorem -/

/-- The unnormalised maximally entangled vector `∑ i, bᵢ ⊗ eᵢ` of the system and an ancilla of the
same dimension. -/
noncomputable def choiVector (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : H ⊗[ℂ] Anc (Module.finrank ℂ H) :=
  ∑ i, stdOrthonormalBasis ℂ H i ⊗ₜ[ℂ] EuclideanSpace.basisFun (Fin (Module.finrank ℂ H)) ℂ i

/-- The **Choi operator** `(Φ ⊗ id) |Ω⟩⟨Ω|`. -/
noncomputable def choiOperator (Φ : SuperOp H K) : Op (K ⊗[ℂ] Anc (Module.finrank ℂ H)) :=
  ampl (Anc (Module.finrank ℂ H)) Φ (rankOne ℂ (choiVector H) (choiVector H))

omit [CompleteSpace K] in
/-- The block `(a, c)` of the Choi operator is `Φ |b_a⟩⟨b_c|`. -/
theorem choiOperator_block [CompleteSpace K] (Φ : SuperOp H K) (a c : Fin (Module.finrank ℂ H)) :
    (tmulRight (EuclideanSpace.basisFun (Fin (Module.finrank ℂ H)) ℂ a)).adjoint ∘L
        choiOperator Φ ∘L tmulRight (EuclideanSpace.basisFun (Fin (Module.finrank ℂ H)) ℂ c)
      = Φ (rankOne ℂ (stdOrthonormalBasis ℂ H a) (stdOrthonormalBasis ℂ H c)) := by
  set b := stdOrthonormalBasis ℂ H
  set e := EuclideanSpace.basisFun (Fin (Module.finrank ℂ H)) ℂ
  have hΩ : rankOne ℂ (choiVector H) (choiVector H)
      = ∑ i, ∑ j, TensorProduct.mapL (rankOne ℂ (b i) (b j)) (rankOne ℂ (e i) (e j)) := by
    simp only [mapL_rankOne]
    refine ContinuousLinearMap.ext fun x => ?_
    simp only [choiVector, b, e, rankOne_apply, _root_.sum_apply, sum_inner, Finset.sum_smul,
      Finset.smul_sum]
  have hC : choiOperator Φ = ∑ i, ∑ j,
      TensorProduct.mapL (Φ (rankOne ℂ (b i) (b j))) (rankOne ℂ (e i) (e j)) := by
    rw [choiOperator, hΩ]
    simp only [map_sum, ampl_mapL]
  rw [hC]
  simp only [ContinuousLinearMap.comp_finsetSum, ContinuousLinearMap.finsetSum_comp,
    adjoint_tmulRight_mapL_tmulRight]
  simp only [rankOne_apply, inner_smul_right, e.inner_eq_ite]
  simp [ite_smul]

/-- **If the Choi operator is positive, the map has Kraus form.** -/
theorem exists_kraus_of_isPositive_choiOperator {Φ : SuperOp H K}
    (h : (choiOperator Φ).IsPositive) : ∃ (n : ℕ) (V : Fin n → H →L[ℂ] K), Φ = krausMap V := by
  set b := stdOrthonormalBasis ℂ H with hb
  set e := EuclideanSpace.basisFun (Fin (Module.finrank ℂ H)) ℂ with he
  obtain ⟨n, v, hv⟩ := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp h
  set V : Fin n → H →L[ℂ] K := fun k => ∑ i, rankOne ℂ ((tmulRight (e i)).adjoint (v k)) (b i)
    with hV
  have hVb : ∀ k i, V k (b i) = (tmulRight (e i)).adjoint (v k) := fun k i => by
    simp only [hV, _root_.sum_apply, rankOne_apply, b.inner_eq_ite, ite_smul, one_smul,
      zero_smul]
    simp
  refine ⟨n, V, ?_⟩
  have hunit : ∀ a c, Φ (rankOne ℂ (b a) (b c)) = krausMap V (rankOne ℂ (b a) (b c)) := by
    intro a c
    have h1 := choiOperator_block Φ a c
    rw [← hb, ← he, hv] at h1
    rw [← h1, krausMap_apply]
    simp only [ContinuousLinearMap.comp_finsetSum, ContinuousLinearMap.finsetSum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [rankOne_comp, comp_rankOne, ContinuousLinearMap.adjoint_adjoint, hVb]
  refine LinearMap.ext fun X => ?_
  have hX : X = ∑ c, ∑ a, ⟪b a, X (b c)⟫_ℂ • rankOne ℂ (b a) (b c) := by
    conv_lhs => rw [← sum_rankOne_apply b X]
    refine Finset.sum_congr rfl fun c _ => ContinuousLinearMap.ext fun x => ?_
    conv_lhs => rw [rankOne_apply, ← b.sum_repr' (X (b c)), Finset.smul_sum]
    simp only [_root_.sum_apply, _root_.smul_apply, rankOne_apply]
    exact Finset.sum_congr rfl fun a _ => smul_comm _ _ _
  rw [hX]
  simp only [map_sum, map_smul, hunit]

/-- **Choi's theorem**: a linear map is completely positive if and only if its Choi operator is
positive, that is, if `Φ ⊗ id` maps one maximally entangled vector to a positive operator. -/
theorem isCompletelyPositive_iff_choiOperator (Φ : SuperOp H K) :
    IsCompletelyPositive Φ ↔ (choiOperator Φ).IsPositive := by
  constructor
  · exact fun h => h _ _ (isPositive_rankOne_self _)
  · intro h
    obtain ⟨n, V, rfl⟩ := exists_kraus_of_isPositive_choiOperator h
    exact isCompletelyPositive_krausMap V

/-- **A linear map is completely positive if and only if it has Kraus form.** -/
theorem isCompletelyPositive_iff_kraus (Φ : SuperOp H K) :
    IsCompletelyPositive Φ ↔ ∃ (n : ℕ) (V : Fin n → H →L[ℂ] K), Φ = krausMap V := by
  constructor
  · exact fun h => exists_kraus_of_isPositive_choiOperator
      ((isCompletelyPositive_iff_choiOperator Φ).mp h)
  · rintro ⟨n, V, rfl⟩
    exact isCompletelyPositive_krausMap V

/-- A completely positive map stays positive with an ancilla of any finite-dimensional space. -/
theorem IsCompletelyPositive.isPositiveMap_ampl {Φ : SuperOp H K} (h : IsCompletelyPositive Φ) :
    IsPositiveMap (ampl E Φ) := by
  obtain ⟨n, V, rfl⟩ := (isCompletelyPositive_iff_kraus Φ).mp h
  exact isPositiveMap_ampl_krausMap V

/-- A completely positive map is positive. -/
theorem IsCompletelyPositive.isPositiveMap {Φ : SuperOp H K} (h : IsCompletelyPositive Φ) :
    IsPositiveMap Φ := by
  obtain ⟨n, V, rfl⟩ := (isCompletelyPositive_iff_kraus Φ).mp h
  exact isPositiveMap_krausMap V

/-- **Kraus form of a channel**: `Φ X = ∑ k, V k X (V k)†` with `∑ k, (V k)† V k = 1`. -/
theorem isChannel_iff_kraus (Φ : SuperOp H K) :
    IsChannel Φ ↔ ∃ (n : ℕ) (V : Fin n → H →L[ℂ] K),
      (∑ k, (V k).adjoint ∘L V k = 1) ∧ Φ = krausMap V := by
  constructor
  · intro h
    obtain ⟨n, V, rfl⟩ := (isCompletelyPositive_iff_kraus Φ).mp h.completelyPositive
    exact ⟨n, V, (isTracePreserving_krausMap_iff V).mp h.tracePreserving, rfl⟩
  · rintro ⟨n, V, hV, rfl⟩
    exact isChannel_krausMap V hV

/-! ### Physical operations -/

/-- The map of density operators given by a channel. -/
noncomputable def IsChannel.apply {Φ : SuperOp H K} (h : IsChannel Φ) (ρ : DensityOperator H) :
    DensityOperator K :=
  applyMap Φ h.completelyPositive.isPositiveMap h.tracePreserving ρ

/-- `Φ ⊗ id` of a channel is a positive trace-preserving map. -/
theorem IsChannel.isTracePreserving_ampl {Φ : SuperOp H K} (h : IsChannel Φ) :
    IsTracePreserving (ampl E Φ) := by
  obtain ⟨n, V, hV, rfl⟩ := (isChannel_iff_kraus Φ).mp h
  rw [ampl_krausMap, isTracePreserving_krausMap_iff]
  have h1 : ∀ k, (TensorProduct.mapL (V k) (1 : Op E)).adjoint ∘L
      TensorProduct.mapL (V k) (1 : Op E)
      = TensorProduct.mapL ((V k).adjoint ∘L V k) (1 : Op E) := fun k => by
    rw [TensorProduct.adjoint_mapL, ← TensorProduct.mapL_comp,
      show (1 : Op E).adjoint = 1 from star_one (Op E)]
    rfl
  simp only [h1]
  refine ContinuousLinearMap.coe_inj.mp (TensorProduct.ext' fun x y => ?_)
  simp only [ContinuousLinearMap.coe_coe, _root_.sum_apply, TensorProduct.mapL_tmul,
    ← TensorProduct.sum_tmul, one_apply_eq_self]
  rw [← _root_.sum_apply, hV, one_apply_eq_self]

/-- **A channel is a physical operation.** -/
theorem IsChannel.isPhysicalOperation {Φ : SuperOp H K} (h : IsChannel Φ) :
    IsPhysicalOperation h.apply where
  respectsMixtures := respectsMixtures_applyMap Φ h.completelyPositive.isPositiveMap
    h.tracePreserving
  extends_to_composite n := by
    refine ⟨applyMap (ampl (Anc n) Φ) h.completelyPositive.isPositiveMap_ampl
      h.isTracePreserving_ampl, respectsMixtures_applyMap _ _ _, fun ρ σ => ?_⟩
    exact DensityOperator.ext (ampl_mapL _ _ _)

omit [CompleteSpace H] in
/-- Doing nothing is a physical operation, so the postulates can be satisfied. -/
theorem isPhysicalOperation_id :
    IsPhysicalOperation (id : DensityOperator H → DensityOperator H) where
  respectsMixtures _ _ _ _ _ := rfl
  extends_to_composite _ := ⟨id, fun _ _ _ _ _ => rfl, fun _ _ => rfl⟩

/-- **The physical operations are exactly the channels**: a map of density operators satisfies the
postulates if and only if it is given by a completely positive trace-preserving linear map. -/
theorem isPhysicalOperation_iff (f : DensityOperator H → DensityOperator K) :
    IsPhysicalOperation f ↔
      ∃ Φ : SuperOp H K, IsChannel Φ ∧ ∀ ρ : DensityOperator H, (f ρ).op = Φ ρ.op := by
  constructor
  · intro hf
    obtain ⟨Φ, hΦ, -⟩ := exists_unique_linearMap hf.respectsMixtures
    refine ⟨Φ, ⟨fun n => ?_, isTracePreserving_of_extends hΦ⟩, fun ρ => (hΦ ρ).symm⟩
    obtain ⟨g, hg, hprod⟩ := hf.extends_to_composite n
    obtain ⟨Ψ, hΨ, -⟩ := exists_unique_linearMap hg
    have h : Ψ = ampl (Anc n) Φ := superOp_tensor_ext fun ρ σ => by
      rw [hΨ, hprod]
      change TensorProduct.mapL (f ρ).op σ.op = ampl (Anc n) Φ (TensorProduct.mapL ρ.op σ.op)
      rw [ampl_mapL, hΦ]
    exact h ▸ isPositiveMap_of_extends hΨ
  · rintro ⟨Φ, hΦ, hf⟩
    have h : f = hΦ.apply := funext fun ρ => DensityOperator.ext (hf ρ)
    rw [h]
    exact hΦ.isPhysicalOperation

/-- **Every physical operation has the Kraus form** `ρ ↦ ∑ k, V k ρ (V k)†` with
`∑ k, (V k)† V k = 1`, and every such formula is a physical operation. -/
theorem isPhysicalOperation_iff_kraus (f : DensityOperator H → DensityOperator K) :
    IsPhysicalOperation f ↔ ∃ (n : ℕ) (V : Fin n → H →L[ℂ] K),
      (∑ k, (V k).adjoint ∘L V k = 1) ∧ ∀ ρ : DensityOperator H, (f ρ).op = krausMap V ρ.op := by
  rw [isPhysicalOperation_iff]
  constructor
  · rintro ⟨Φ, hΦ, hf⟩
    obtain ⟨n, V, hV, rfl⟩ := (isChannel_iff_kraus Φ).mp hΦ
    exact ⟨n, V, hV, hf⟩
  · rintro ⟨n, V, hV, hf⟩
    exact ⟨krausMap V, isChannel_krausMap V hV, hf⟩

end PhysicsMath.QuantumMechanics.Channels
