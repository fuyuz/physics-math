module

public import PhysicsMath.QuantumMechanics.Channels.Kraus

/-!
# Unitary dilation: a channel is a unitary evolution of a larger system

Every channel comes from an isometry into a larger system followed by ignoring the additional part,
the environment (Stinespring). If input and output are the same system, the isometry extends to a
unitary operator: the system together with an environment that starts in a fixed pure state evolves
unitarily, and the environment is then ignored. Conversely every such process is a channel. So the
most general physical operation needs no dynamics beyond unitary evolution; that every unitary
operator is a Schrödinger evolution is shown in `Schrodinger`.

## Main definitions
- `partialTrace E`: ignoring the part `E` of a composite system
- `dilationMap U e`: `X ↦ Tr_E (U (X ⊗ |e⟩⟨e|) U†)`

## Main results
- `isChannel_iff_isometry`: **Stinespring's theorem**, `Φ X = Tr_E (W X W†)` with `W† W = 1`
- `isChannel_iff_unitary`: **unitary dilation**, `Φ X = Tr_E (U (X ⊗ |e⟩⟨e|) U†)`
- `isPhysicalOperation_iff_unitary`: the same for physical operations on density operators

## Not covered
Environments that are initially correlated with the system, and infinite dimensions.

## References
- W. F. Stinespring, Proc. Amer. Math. Soc. 6, 211 (1955)
- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, §8.2.3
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

/-! ### Ignoring the environment -/

/-- The partial trace over `E`, as a linear map: the state of the first part when the second part
is ignored. -/
noncomputable def partialTrace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] : SuperOp (H ⊗[ℂ] E) H :=
  krausMap fun k => (tmulRight (stdOrthonormalBasis ℂ E k)).adjoint

omit [CompleteSpace E] in
/-- The partial trace `partialTrace` is the one of the reduced density operator. -/
theorem partialTrace_op (ρ : DensityOperator (H ⊗[ℂ] E)) :
    partialTrace E ρ.op = ρ.reducedFst.op := by
  simp only [partialTrace, krausMap_apply, ContinuousLinearMap.adjoint_adjoint]
  rfl

omit [CompleteSpace E] in
/-- `Σₖ (· ⊗ bₖ) (· ⊗ bₖ)† = 1`. -/
theorem sum_tmulRight_comp_adjoint {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E) :
    ∑ k, tmulRight (H₁ := H) (b k) ∘L (tmulRight (b k)).adjoint = 1 := by
  have h := sum_tmulRight_conj b (1 : Op H)
  rwa [ContinuousLinearMap.rTensor_one] at h

omit [CompleteSpace E] in
/-- `Tr_E (A ⊗ B) = (Tr B) A`, computed in any orthonormal basis of `E`. -/
theorem krausMap_tmulRight_adjoint_mapL {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E)
    (A : Op H) (B : Op E) :
    krausMap (fun k => (tmulRight (b k)).adjoint) (TensorProduct.mapL A B) = tr B • A := by
  simp only [krausMap_apply, ContinuousLinearMap.adjoint_adjoint,
    adjoint_tmulRight_mapL_tmulRight, ← Finset.sum_smul]
  rw [tr, LinearMap.trace_eq_sum_inner _ b]
  rfl

omit [CompleteSpace E] in
/-- The partial trace can be computed in any orthonormal basis of the environment. -/
theorem partialTrace_eq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E) :
    partialTrace (H := H) E = krausMap fun k => (tmulRight (b k)).adjoint :=
  superOp_mapL_ext fun A B => by
    rw [partialTrace, krausMap_tmulRight_adjoint_mapL, krausMap_tmulRight_adjoint_mapL]

omit [CompleteSpace E] in
/-- **Ignoring a part of a system is a channel.** -/
theorem isChannel_partialTrace : IsChannel (partialTrace (H := H) E) := by
  refine isChannel_krausMap _ ?_
  simp only [ContinuousLinearMap.adjoint_adjoint]
  exact sum_tmulRight_comp_adjoint _

/-! ### Stinespring's theorem -/

omit [CompleteSpace E] in
/-- `(· ⊗ b)† (· ⊗ c) = ⟨b, c⟩`. -/
theorem adjoint_tmulRight_comp_tmulRight (b c : E) :
    (tmulRight (H₁ := H) b).adjoint ∘L tmulRight c = ⟪b, c⟫_ℂ • (1 : Op H) := by
  refine ContinuousLinearMap.ext fun x => ?_
  change (tmulRight b).adjoint (x ⊗ₜ c) = ⟪b, c⟫_ℂ • x
  rw [adjoint_tmulRight_tmul]

/-- **Stinespring's theorem**: a linear map is a channel if and only if it is an isometry `W` into
a larger system followed by ignoring the environment. -/
theorem isChannel_iff_isometry (Φ : SuperOp H K) :
    IsChannel Φ ↔ ∃ (n : ℕ) (W : H →L[ℂ] K ⊗[ℂ] Anc n), W.adjoint ∘L W = 1 ∧
      ∀ X : Op H, Φ X = partialTrace (Anc n) (W ∘L X ∘L W.adjoint) := by
  constructor
  · intro h
    obtain ⟨n, V, hV, rfl⟩ := (isChannel_iff_kraus Φ).mp h
    set e := EuclideanSpace.basisFun (Fin n) ℂ with he
    set W : H →L[ℂ] K ⊗[ℂ] Anc n := ∑ k, tmulRight (e k) ∘L V k with hW
    have hWadj : W.adjoint = ∑ k, (V k).adjoint ∘L (tmulRight (e k)).adjoint := by
      rw [hW, map_sum]
      simp only [ContinuousLinearMap.adjoint_comp]
    have htW : ∀ k, (tmulRight (e k)).adjoint ∘L W = V k := fun k => by
      rw [hW, ContinuousLinearMap.comp_finsetSum]
      simp only [← ContinuousLinearMap.comp_assoc, adjoint_tmulRight_comp_tmulRight,
        e.inner_eq_ite, ite_smul, one_smul, zero_smul]
      rw [Finset.sum_eq_single k]
      · simp [ContinuousLinearMap.one_def]
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    refine ⟨n, W, ?_, fun X => ?_⟩
    · rw [hWadj, ContinuousLinearMap.finsetSum_comp]
      simp only [ContinuousLinearMap.comp_assoc, htW]
      exact hV
    · rw [partialTrace_eq e, krausMap_apply, krausMap_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ContinuousLinearMap.adjoint_adjoint, ← htW k, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_adjoint]
      rfl
  · rintro ⟨n, W, hW, hΦ⟩
    set e := EuclideanSpace.basisFun (Fin n) ℂ with he
    have h : Φ = krausMap fun k => (tmulRight (e k)).adjoint ∘L W := by
      refine LinearMap.ext fun X => ?_
      rw [hΦ, partialTrace_eq e, krausMap_apply, krausMap_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ContinuousLinearMap.adjoint_comp]
      rfl
    rw [h]
    refine isChannel_krausMap _ ?_
    have h1 : ∀ k, ((tmulRight (e k)).adjoint ∘L W).adjoint ∘L ((tmulRight (e k)).adjoint ∘L W)
        = W.adjoint ∘L (tmulRight (e k) ∘L (tmulRight (e k)).adjoint) ∘L W := fun k => by
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
      simp only [ContinuousLinearMap.comp_assoc]
    simp only [h1, ← ContinuousLinearMap.comp_finsetSum, ← ContinuousLinearMap.finsetSum_comp,
      sum_tmulRight_comp_adjoint, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
    exact hW

/-! ### Unitary dilation -/

/-- The system, together with an environment in the state `e`, evolves by `U`, and the environment
is then ignored. The Kraus operators are `(1 ⊗ ⟨bₖ|) U (1 ⊗ |e⟩)`. -/
noncomputable def dilationMap (U : Op (H ⊗[ℂ] E)) (e : E) : SuperOp H H :=
  krausMap fun k => (tmulRight (stdOrthonormalBasis ℂ E k)).adjoint ∘L U ∘L tmulRight e

omit [CompleteSpace E] in
/-- `dilationMap U e X = Tr_E (U (X ⊗ |e⟩⟨e|) U†)`. -/
theorem dilationMap_apply (U : Op (H ⊗[ℂ] E)) (e : E) (X : Op H) :
    dilationMap U e X
      = partialTrace E (U * TensorProduct.mapL X (rankOne ℂ e e) * star U) := by
  rw [← tmulRight_comp_adjoint, dilationMap, partialTrace, krausMap_apply, krausMap_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.star_eq_adjoint]
  rfl

omit [CompleteSpace E] in
/-- **Unitary evolution with a fresh environment is a channel.** -/
theorem isChannel_dilationMap (U : unitary (Op (H ⊗[ℂ] E))) (e : State E) :
    IsChannel (dilationMap (U : Op (H ⊗[ℂ] E)) e.vec) := by
  refine isChannel_krausMap _ ?_
  set b := stdOrthonormalBasis ℂ E
  set U' : Op (H ⊗[ℂ] E) := (U : Op (H ⊗[ℂ] E))
  set t : H →L[ℂ] H ⊗[ℂ] E := tmulRight e.vec
  have h1 : ∀ k, ((tmulRight (b k)).adjoint ∘L U' ∘L t).adjoint ∘L
      ((tmulRight (b k)).adjoint ∘L U' ∘L t)
      = t.adjoint ∘L (U'.adjoint * (tmulRight (b k) ∘L (tmulRight (b k)).adjoint) * U') ∘L t :=
    fun k => by
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_adjoint]
      rfl
  have hU : U'.adjoint * U' = 1 := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact Unitary.coe_star_mul_self U
  simp only [h1, ← ContinuousLinearMap.comp_finsetSum, ← ContinuousLinearMap.finsetSum_comp,
    ← Finset.sum_mul, ← Finset.mul_sum, sum_tmulRight_comp_adjoint, mul_one, hU]
  rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, adjoint_tmulRight_comp_tmulRight,
    inner_self_eq_norm_sq_to_K, e.norm_vec]
  simp

/-- The unit vector `(1, 0, …, 0)` of an `n + 1`-dimensional environment. -/
noncomputable def ancState (n : ℕ) : State (Anc (n + 1)) :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

omit [CompleteSpace E] in
/-- Every isometry `W : H → H ⊗ E` is the restriction of a unitary operator to the states in which
the environment is in a given pure state. -/
theorem exists_unitary_of_isometry (W : H →L[ℂ] H ⊗[ℂ] E) (hW : W.adjoint ∘L W = 1)
    (e : State E) : ∃ U : unitary (Op (H ⊗[ℂ] E)),
      (U : Op (H ⊗[ℂ] E)) ∘L tmulRight e.vec = W := by
  let J : H →ₗᵢ[ℂ] H ⊗[ℂ] E :=
    { toLinearMap := (tmulRight e.vec : H →L[ℂ] H ⊗[ℂ] E)
      norm_map' := fun x => by
        change ‖x ⊗ₜ[ℂ] e.vec‖ = ‖x‖
        rw [TensorProduct.norm_tmul, e.norm_vec, mul_one] }
  let W' : H →ₗᵢ[ℂ] H ⊗[ℂ] E :=
    { toLinearMap := (W : H →ₗ[ℂ] H ⊗[ℂ] E)
      norm_map' := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self W).mpr hW }
  let L : LinearMap.range J.toLinearMap →ₗᵢ[ℂ] H ⊗[ℂ] E :=
    W'.comp J.equivRange.symm.toLinearIsometry
  set U₀ := L.extend.toLinearIsometryEquiv rfl with hU₀
  refine ⟨Unitary.linearIsometryEquiv.symm U₀, ContinuousLinearMap.ext fun x => ?_⟩
  have h := L.extend_apply (J.equivRange x)
  change L.extend (J x) = W x
  refine h.trans ?_
  change W' (J.equivRange.symm (J.equivRange x)) = W x
  rw [LinearIsometryEquiv.symm_apply_apply]
  rfl

/-- **Unitary dilation**: a linear map from a system to itself is a channel if and only if it is a
unitary evolution of the system and an environment that starts in a fixed pure state, followed by
ignoring the environment. -/
theorem isChannel_iff_unitary (Φ : SuperOp H H) :
    IsChannel Φ ↔ ∃ (n : ℕ) (U : unitary (Op (H ⊗[ℂ] Anc n))) (e : State (Anc n)),
      Φ = dilationMap (U : Op (H ⊗[ℂ] Anc n)) e.vec := by
  constructor
  · intro h
    obtain ⟨n, V, hV, hΦ⟩ := (isChannel_iff_kraus Φ).mp h
    -- add a zero Kraus operator, so that the environment is not zero-dimensional
    set V' : Fin (n + 1) → Op H := Fin.cons 0 V with hV'
    have hsum : ∑ k, (V' k).adjoint ∘L V' k = 1 := by
      rw [Fin.sum_univ_succ]
      simpa [hV'] using hV
    have hΦ' : Φ = krausMap V' := by
      rw [hΦ]
      refine LinearMap.ext fun X => ?_
      rw [krausMap_apply, krausMap_apply, Fin.sum_univ_succ]
      simp [hV']
    set b := EuclideanSpace.basisFun (Fin (n + 1)) ℂ with hb
    set W : H →L[ℂ] H ⊗[ℂ] Anc (n + 1) := ∑ k, tmulRight (b k) ∘L V' k with hW
    have htW : ∀ k, (tmulRight (b k)).adjoint ∘L W = V' k := fun k => by
      rw [hW, ContinuousLinearMap.comp_finsetSum]
      simp only [← ContinuousLinearMap.comp_assoc, adjoint_tmulRight_comp_tmulRight,
        b.inner_eq_ite, ite_smul, one_smul, zero_smul]
      rw [Finset.sum_eq_single k]
      · simp [ContinuousLinearMap.one_def]
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    have hiso : W.adjoint ∘L W = 1 := by
      have hWadj : W.adjoint = ∑ k, (V' k).adjoint ∘L (tmulRight (b k)).adjoint := by
        rw [hW, map_sum]
        simp only [ContinuousLinearMap.adjoint_comp]
      rw [hWadj, ContinuousLinearMap.finsetSum_comp]
      simp only [ContinuousLinearMap.comp_assoc, htW]
      exact hsum
    obtain ⟨U, hU⟩ := exists_unitary_of_isometry W hiso (ancState n)
    refine ⟨n + 1, U, ancState n, ?_⟩
    rw [hΦ']
    refine LinearMap.ext fun X => ?_
    have hd : dilationMap (U : Op (H ⊗[ℂ] Anc (n + 1))) (ancState n).vec
        = krausMap fun k => (tmulRight (b k)).adjoint ∘L W := by
      refine LinearMap.ext fun Y => ?_
      rw [dilationMap_apply, ← tmulRight_comp_adjoint, partialTrace_eq b, krausMap_apply,
        krausMap_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hU, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.star_eq_adjoint]
      rfl
    rw [hd]
    simp only [htW]
  · rintro ⟨n, U, e, rfl⟩
    exact isChannel_dilationMap U e

/-! ### Density operators -/

/-- The density operator `U ρ U†` after the unitary evolution `U`. -/
noncomputable def _root_.PhysicsMath.QuantumMechanics.MixedStates.DensityOperator.conjUnitary
    (ρ : DensityOperator H) (U : unitary (Op H)) : DensityOperator H where
  op := (U : Op H) * ρ.op * star (U : Op H)
  isPositive := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact ρ.isPositive.conj_adjoint (U : Op H)
  tr_op := by
    rw [tr_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self, one_mul, ρ.tr_op]

/-- **Every physical operation on a system is a unitary evolution of the system and a fresh
environment**, `ρ ↦ Tr_E (U (ρ ⊗ |e⟩⟨e|) U†)`, and every such process is a physical operation. -/
theorem isPhysicalOperation_iff_unitary (f : DensityOperator H → DensityOperator H) :
    IsPhysicalOperation f ↔
      ∃ (n : ℕ) (U : unitary (Op (H ⊗[ℂ] Anc n))) (e : State (Anc n)),
        ∀ ρ : DensityOperator H, f ρ = ((ρ.tmul (ofState e)).conjUnitary U).reducedFst := by
  have key : ∀ (n : ℕ) (U : unitary (Op (H ⊗[ℂ] Anc n))) (e : State (Anc n))
      (ρ : DensityOperator H), dilationMap (U : Op (H ⊗[ℂ] Anc n)) e.vec ρ.op
        = ((ρ.tmul (ofState e)).conjUnitary U).reducedFst.op := fun n U e ρ => by
    rw [dilationMap_apply, ← partialTrace_op]
    rfl
  rw [isPhysicalOperation_iff]
  constructor
  · rintro ⟨Φ, hΦ, hf⟩
    obtain ⟨n, U, e, rfl⟩ := (isChannel_iff_unitary Φ).mp hΦ
    exact ⟨n, U, e, fun ρ => DensityOperator.ext ((hf ρ).trans (key n U e ρ))⟩
  · rintro ⟨n, U, e, hf⟩
    refine ⟨_, isChannel_dilationMap U e, fun ρ => ?_⟩
    rw [hf, key]

end PhysicsMath.QuantumMechanics.Channels
