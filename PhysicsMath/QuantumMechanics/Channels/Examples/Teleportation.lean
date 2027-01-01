module

public import PhysicsMath.QuantumMechanics.Channels.Kraus
public import PhysicsMath.QuantumMechanics.Composite.Examples.BellState

/-!
# Quantum teleportation

Three qubits `(A ⊗ B) ⊗ C`: the qubit `A` is in an unknown state `ψ`, and `B`, `C` are a Bell pair.
`A` and `B` are measured in the Bell basis `(Uₘ ⊗ 1) Φ⁺`. The outcome `m` is two classical bits.
After the correction `Uₘ`, the qubit `C` is in the state `ψ`, for every outcome.

The statements about the qubit `C` after the measurement are given as probabilities of joint
outcomes with any later measurement of `C`, so only the Born rule is used and no projection
postulate.

## Main definitions
- `correction m`: the Pauli operator `X^m₁ Z^m₂`
- `bellBasis`: the orthonormal Bell basis
- `teleportState ψ`: the initial state of the three qubits

## Main results
- `bellMeasurement_proj_teleportVec`: the component of the outcome `m` is `βₘ ⊗ (½ Uₘ† ψ)`
- `correction_bellMeasurement_proj`: after the correction it is `βₘ ⊗ (½ ψ)`
- `isBornDistribution_bellOutcome`: each outcome has probability `1/4`
- `born_after_correction`: joint probabilities after the correction are `¼` times those of `ψ`
- `reducedSnd_teleportState`, `sum_uncorrected`: without the classical bits `C` is maximally mixed,
  so nothing is transmitted faster than light

## Not covered
Noisy Bell pairs, imperfect measurements.

## References
- C. H. Bennett et al., *Teleporting an unknown quantum state via dual classical and
  Einstein-Podolsky-Rosen channels*, Phys. Rev. Lett. 70, 1895 (1993)
- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, §1.3.7
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct ComplexOrder

namespace PhysicsMath.QuantumMechanics.Channels.Teleportation

open Foundations Foundations.SpinHalf Composite MixedStates MixedStates.DensityOperator
  InnerProductSpace

/-- `⟨c x, y⟩ = c̄ ⟨x, y⟩` on a tensor product. -/
private theorem tensor_inner_smul_left {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] (x y : E ⊗[ℂ] F)
    (c : ℂ) : ⟪c • x, y⟫_ℂ = starRingEnd ℂ c * ⟪x, y⟫_ℂ :=
  inner_smul_left x y c

/-- `⟨x, c y⟩ = c ⟨x, y⟩` on a tensor product. -/
private theorem tensor_inner_smul_right {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] (x y : E ⊗[ℂ] F)
    (c : ℂ) : ⟪x, c • y⟫_ℂ = c * ⟪x, y⟫_ℂ :=
  inner_smul_right x y c

/-- The inner product with a sum on a tensor product. -/
private theorem tensor_sum_inner {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] {ι : Type*}
    (s : Finset ι) (f : ι → E ⊗[ℂ] F) (x : E ⊗[ℂ] F) :
    ⟪∑ i ∈ s, f i, x⟫_ℂ = ∑ i ∈ s, ⟪f i, x⟫_ℂ :=
  sum_inner s f x

/-- The inner product with a sum on a tensor product. -/
private theorem tensor_inner_sum {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] {ι : Type*}
    (s : Finset ι) (f : ι → E ⊗[ℂ] F) (x : E ⊗[ℂ] F) :
    ⟪x, ∑ i ∈ s, f i⟫_ℂ = ∑ i ∈ s, ⟪x, f i⟫_ℂ :=
  inner_sum s f x

/-- The computational basis of a qubit. -/
noncomputable abbrev e : OrthonormalBasis (Fin 2) ℂ Spinor := EuclideanSpace.basisFun (Fin 2) ℂ

/-- The labels of the four outcomes: two classical bits. -/
abbrev Outcome := Fin 2 × Fin 2

/-- The matrix `X^m₁ Z^m₂`. -/
noncomputable def pauliMatrix (m : Outcome) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0] ^ (m.1 : ℕ) * !![1, 0; 0, -1] ^ (m.2 : ℕ)

/-- The correction `Uₘ = X^m₁ Z^m₂`. -/
noncomputable def correction (m : Outcome) : Op Spinor := op (pauliMatrix m)

/-- `X^m₁ Z^m₂` is a unitary matrix. -/
theorem star_pauliMatrix_mul (m : Outcome) : star (pauliMatrix m) * pauliMatrix m = 1 := by
  obtain ⟨x, z⟩ := m
  fin_cases x <;> fin_cases z <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- The corrections are unitary. -/
theorem star_correction_mul (m : Outcome) : star (correction m) * correction m = 1 := by
  rw [correction, ← map_star, ← map_mul, star_pauliMatrix_mul, map_one]

/-- `Uₘ Uₘ† = 1`. -/
theorem correction_mul_star (m : Outcome) : correction m * star (correction m) = 1 := by
  rw [correction, ← map_star, ← map_mul, mul_eq_one_comm.mp (star_pauliMatrix_mul m), map_one]

/-- `Uₘ (Uₘ† v) = v`. -/
theorem correction_adjoint_apply (m : Outcome) (v : Spinor) :
    correction m ((correction m).adjoint v) = v := by
  rw [← ContinuousLinearMap.star_eq_adjoint, ← mul_apply_eq_comp, correction_mul_star,
    one_apply_eq_self]

/-- `Uₘ†` preserves the norm. -/
theorem norm_correction_adjoint (m : Outcome) (v : Spinor) :
    ‖(correction m).adjoint v‖ = ‖v‖ := by
  refine (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mpr ?_ v
  rw [ContinuousLinearMap.adjoint_adjoint, ← ContinuousLinearMap.star_eq_adjoint]
  exact correction_mul_star m

/-- The Pauli operators are orthogonal: `Tr (Uₘ† Uₙ) = 2 δₘₙ`. -/
theorem sum_inner_correction (m n : Outcome) :
    ∑ i, ⟪correction m (e i), correction n (e i)⟫_ℂ = if m = n then 2 else 0 := by
  have h : ∀ i, ⟪correction m (e i), correction n (e i)⟫_ℂ
      = (star (pauliMatrix m) * pauliMatrix n) i i := fun i => by
    have h1 : ∀ (k : Outcome) (j), (correction k (e i)) j = pauliMatrix k j i := fun k j => by
      change Matrix.mulVec (pauliMatrix k) (e i).ofLp j = _
      simp [Matrix.mulVec, dotProduct]
    simp only [PiLp.inner_apply, h1, Matrix.mul_apply, Matrix.star_apply, RCLike.inner_apply,
      RCLike.star_def, mul_comm]
  simp only [h]
  obtain ⟨x, z⟩ := m
  obtain ⟨y, w⟩ := n
  fin_cases x <;> fin_cases z <;> fin_cases y <;> fin_cases w <;>
    simp [pauliMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- The Bell vector `βₘ = (Uₘ ⊗ 1) (↑↑ + ↓↓)/√2`. -/
noncomputable def bellVector (m : Outcome) : Spinor ⊗[ℂ] Spinor :=
  (√2 : ℂ)⁻¹ • ∑ i, correction m (e i) ⊗ₜ[ℂ] e i

/-- The four Bell vectors are orthonormal. -/
theorem orthonormal_bellVector : Orthonormal ℂ bellVector := by
  rw [orthonormal_iff_ite]
  intro m n
  have h : ⟪bellVector m, bellVector n⟫_ℂ
      = 2⁻¹ * ∑ i, ⟪correction m (e i), correction n (e i)⟫_ℂ := by
    rw [bellVector, bellVector, tensor_inner_smul_left, tensor_inner_smul_right, ← mul_assoc,
      map_inv₀, Complex.conj_ofReal, inv_sqrt_two_mul_self, tensor_sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tensor_inner_sum, Finset.sum_eq_single i]
    · rw [TensorProduct.inner_tmul, e.inner_eq_ite, ite_eq_left rfl, mul_one]
    · intro j _ hj
      rw [TensorProduct.inner_tmul, e.inner_eq_ite, ite_eq_right (Ne.symm hj), mul_zero]
    · simp
  rw [h, sum_inner_correction]
  split_ifs <;> simp

/-- The Bell basis of two qubits. -/
noncomputable def bellBasis : OrthonormalBasis Outcome ℂ (Spinor ⊗[ℂ] Spinor) :=
  OrthonormalBasis.mk orthonormal_bellVector (by
    rw [orthonormal_bellVector.linearIndependent.span_eq_top_of_card_eq_finrank]
    simp [Module.finrank_tensorProduct])

/-- The vectors of `bellBasis`. -/
theorem bellBasis_apply (m : Outcome) : bellBasis m = bellVector m := by
  simp [bellBasis]

/-- The measurement of two qubits in the Bell basis. -/
noncomputable def bellMeasurement : ProjectiveMeasurement (Spinor ⊗[ℂ] Spinor) Outcome where
  proj m := rankOne ℂ (bellBasis m) (bellBasis m)
  isStarProjection m := isStarProjection_rankOne_self (bellBasis.orthonormal.1 m)
  sum_proj := bellBasis.sum_rankOne_eq_id

/-- The vector `ψ ⊗ Φ⁺`, with the tensor factors bracketed as `(A ⊗ B) ⊗ C`. -/
noncomputable def teleportVec (ψ : Spinor) : (Spinor ⊗[ℂ] Spinor) ⊗[ℂ] Spinor :=
  (√2 : ℂ)⁻¹ • ∑ j, (ψ ⊗ₜ[ℂ] e j) ⊗ₜ[ℂ] e j

/-- `teleportVec ψ` is `ψ ⊗ bell`, up to the bracketing. -/
theorem assoc_teleportVec (ψ : Spinor) :
    TensorProduct.assoc ℂ Spinor Spinor Spinor (teleportVec ψ) = ψ ⊗ₜ[ℂ] bell.vec := by
  have h0 : (!₂[1, 0] : Spinor) = e 0 := by
    ext i
    fin_cases i <;> simp
  have h1 : (!₂[0, 1] : Spinor) = e 1 := by
    ext i
    fin_cases i <;> simp
  change _ = ψ ⊗ₜ[ℂ] bellVec
  rw [teleportVec, bellVec, h0, h1, map_smul, map_sum, Fin.sum_univ_two, TensorProduct.assoc_tmul,
    TensorProduct.assoc_tmul, TensorProduct.tmul_smul, TensorProduct.tmul_add]

/-- **The state after a Bell measurement**: the component of the outcome `m` is
`βₘ ⊗ (½ Uₘ† ψ)`. -/
theorem bellMeasurement_proj_teleportVec (ψ : Spinor) (m : Outcome) :
    (bellMeasurement.proj m).rTensor Spinor (teleportVec ψ)
      = bellBasis m ⊗ₜ[ℂ] ((2⁻¹ : ℂ) • (correction m).adjoint ψ) := by
  have hβ : ∀ j, ⟪bellBasis m, ψ ⊗ₜ[ℂ] e j⟫_ℂ
      = (√2 : ℂ)⁻¹ * ⟪e j, (correction m).adjoint ψ⟫_ℂ := fun j => by
    rw [bellBasis_apply, bellVector, tensor_inner_smul_left, map_inv₀, Complex.conj_ofReal,
      tensor_sum_inner, ContinuousLinearMap.adjoint_inner_right]
    congr 1
    rw [Finset.sum_eq_single j]
    · rw [TensorProduct.inner_tmul, e.inner_eq_ite, ite_eq_left rfl, mul_one]
    · intro i _ hi
      rw [TensorProduct.inner_tmul, e.inner_eq_ite, ite_eq_right hi, mul_zero]
    · simp
  have hterm : ∀ j, (bellMeasurement.proj m).rTensor Spinor ((ψ ⊗ₜ[ℂ] e j) ⊗ₜ[ℂ] e j)
      = (√2 : ℂ)⁻¹ • bellBasis m ⊗ₜ[ℂ] (⟪e j, (correction m).adjoint ψ⟫_ℂ • e j) := fun j => by
    rw [ContinuousLinearMap.rTensor_tmul]
    change (rankOne ℂ (bellBasis m) (bellBasis m)) (ψ ⊗ₜ[ℂ] e j) ⊗ₜ[ℂ] e j = _
    rw [rankOne_apply, hβ]
    simp only [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul]
  rw [teleportVec, map_smul, map_sum]
  simp only [hterm]
  rw [← Finset.smul_sum, ← TensorProduct.tmul_sum, e.sum_repr', smul_smul,
    inv_sqrt_two_mul_self, TensorProduct.tmul_smul]

/-- **Teleportation**: after the correction `Uₘ` the qubit `C` carries `ψ`, for every outcome. -/
theorem correction_bellMeasurement_proj (ψ : Spinor) (m : Outcome) :
    (correction m).lTensor (Spinor ⊗[ℂ] Spinor)
        ((bellMeasurement.proj m).rTensor Spinor (teleportVec ψ))
      = bellBasis m ⊗ₜ[ℂ] ((2⁻¹ : ℂ) • ψ) := by
  rw [bellMeasurement_proj_teleportVec, ContinuousLinearMap.lTensor_tmul, map_smul,
    correction_adjoint_apply]

/-- The initial state `ψ ⊗ Φ⁺` of the three qubits. -/
noncomputable def teleportState (ψ : State Spinor) :
    State ((Spinor ⊗[ℂ] Spinor) ⊗[ℂ] Spinor) :=
  ⟨teleportVec ψ.vec, by
    have h := (TensorProduct.assocIsometry ℂ Spinor Spinor Spinor).norm_map (teleportVec ψ.vec)
    rw [show TensorProduct.assocIsometry ℂ Spinor Spinor Spinor (teleportVec ψ.vec)
        = ψ.vec ⊗ₜ[ℂ] bell.vec from assoc_teleportVec ψ.vec, TensorProduct.norm_tmul,
      ψ.norm_vec, bell.norm_vec, mul_one] at h
    exact h.symm⟩

/-- The probability of the Bell outcome `m` together with the outcome `j` of the measurement `M` of
the qubit `C`, made without correction, is `¼` times the probability of `j` in `Uₘ† ψ`. -/
theorem born_bell_joint {κ : Type*} [Fintype κ] (M : ProjectiveMeasurement Spinor κ)
    (ψ : State Spinor) {p : Outcome × κ → ℝ}
    (hp : IsBornDistribution (jointMeasurement bellMeasurement M) (teleportState ψ) p)
    (m : Outcome) (j : κ) :
    p (m, j) = 1 / 4 * ‖M.proj j ((correction m).adjoint ψ.vec)‖ ^ 2 := by
  have h : TensorProduct.mapL (bellMeasurement.proj m) (M.proj j) (teleportVec ψ.vec)
      = bellBasis m ⊗ₜ[ℂ] M.proj j ((2⁻¹ : ℂ) • (correction m).adjoint ψ.vec) := by
    rw [mapL_apply_eq_lTensor_rTensor, bellMeasurement_proj_teleportVec,
      ContinuousLinearMap.lTensor_tmul]
  rw [hp.born]
  change ‖TensorProduct.mapL (bellMeasurement.proj m) (M.proj j) (teleportVec ψ.vec)‖ ^ 2 = _
  rw [h, TensorProduct.norm_tmul, bellBasis.orthonormal.1, one_mul, map_smul, norm_smul, mul_pow]
  norm_num

/-- **Each Bell outcome has probability `1/4`**, whatever the input state. -/
theorem isBornDistribution_bellOutcome (ψ : State Spinor) :
    IsBornDistribution (localFst bellMeasurement) (teleportState ψ) fun _ => 1 / 4 := by
  refine ⟨fun m => ?_⟩
  change _ = ‖(bellMeasurement.proj m).rTensor Spinor (teleportVec ψ.vec)‖ ^ 2
  rw [bellMeasurement_proj_teleportVec, TensorProduct.norm_tmul, bellBasis.orthonormal.1, one_mul,
    norm_smul, norm_correction_adjoint, ψ.norm_vec]
  norm_num

/-- **The target qubit is in the state `ψ` after the correction**: the joint probability of the
Bell outcome `m` and the outcome `j` of any measurement `M` on the corrected qubit, that is, of
`Uₘ† P j Uₘ` on the uncorrected one, is `¼` times the probability of `j` in the input state. -/
theorem born_after_correction {κ : Type*} [Fintype κ] (M : ProjectiveMeasurement Spinor κ)
    (ψ : State Spinor) (m : Outcome) (j : κ) :
    ‖(M.proj j).lTensor (Spinor ⊗[ℂ] Spinor) ((correction m).lTensor (Spinor ⊗[ℂ] Spinor)
        ((bellMeasurement.proj m).rTensor Spinor (teleportState ψ).vec))‖ ^ 2
      = 1 / 4 * ‖M.proj j ψ.vec‖ ^ 2 := by
  change ‖(M.proj j).lTensor (Spinor ⊗[ℂ] Spinor) ((correction m).lTensor (Spinor ⊗[ℂ] Spinor)
    ((bellMeasurement.proj m).rTensor Spinor (teleportVec ψ.vec)))‖ ^ 2 = _
  rw [correction_bellMeasurement_proj, ContinuousLinearMap.lTensor_tmul, TensorProduct.norm_tmul,
    bellBasis.orthonormal.1, one_mul, map_smul, norm_smul, mul_pow]
  norm_num

/-- **Before the correction the target qubit is maximally mixed**: the reduced state of `C` does
not depend on `ψ`. -/
theorem reducedSnd_teleportState (ψ : State Spinor) :
    (ofState (teleportState ψ)).reducedSnd.op = (2⁻¹ : ℂ) • (1 : Op Spinor) := by
  refine eq_of_tr_mul_eq fun B => ?_
  rw [tr_reducedSnd_mul, tr_ofState_mul, smul_mul_assoc, one_mul, tr_smul]
  change ⟪teleportVec ψ.vec, B.lTensor (Spinor ⊗[ℂ] Spinor) (teleportVec ψ.vec)⟫_ℂ = _
  have htr : tr B = ∑ j, ⟪e j, B (e j)⟫_ℂ := LinearMap.trace_eq_sum_inner _ e
  have h : ∀ j k, ⟪(ψ.vec ⊗ₜ[ℂ] e j) ⊗ₜ[ℂ] e j, (ψ.vec ⊗ₜ[ℂ] e k) ⊗ₜ[ℂ] B (e k)⟫_ℂ
      = if j = k then ⟪e j, B (e k)⟫_ℂ else 0 := fun j k => by
    rw [TensorProduct.inner_tmul, TensorProduct.inner_tmul, inner_self_eq_norm_sq_to_K,
      ψ.norm_vec, e.inner_eq_ite]
    split_ifs <;> simp
  rw [teleportVec, map_smul, map_sum]
  simp only [ContinuousLinearMap.lTensor_tmul]
  rw [tensor_inner_smul_left, tensor_inner_smul_right, ← mul_assoc, map_inv₀,
    Complex.conj_ofReal, inv_sqrt_two_mul_self, htr, tensor_sum_inner]
  congr 1
  simp only [tensor_inner_sum, h, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The same, seen as an average over the outcomes: the four uncorrected states, each with
probability `1/4`, add up to the maximally mixed state. So without the two classical bits nothing is
transmitted. -/
theorem sum_uncorrected (ψ : State Spinor) :
    ∑ m, rankOne ℂ ((2⁻¹ : ℂ) • (correction m).adjoint ψ.vec)
        ((2⁻¹ : ℂ) • (correction m).adjoint ψ.vec) = (2⁻¹ : ℂ) • (1 : Op Spinor) := by
  rw [← reducedSnd_teleportState ψ]
  refine eq_of_tr_mul_eq fun B => ?_
  rw [tr_reducedSnd_mul, tr_ofState_mul, Finset.sum_mul, tr_sum]
  set v : Outcome → Spinor := fun m => (2⁻¹ : ℂ) • (correction m).adjoint ψ.vec with hv
  have hdec : teleportVec ψ.vec = ∑ m, bellBasis m ⊗ₜ[ℂ] v m := by
    have h : ∑ m, (bellMeasurement.proj m).rTensor Spinor (teleportVec ψ.vec)
        = teleportVec ψ.vec :=
      (localFst (H₂ := Spinor) bellMeasurement).sum_proj_apply _
    rw [← h]
    exact Finset.sum_congr rfl fun m _ => bellMeasurement_proj_teleportVec _ _
  change _ = ⟪teleportVec ψ.vec, B.lTensor (Spinor ⊗[ℂ] Spinor) (teleportVec ψ.vec)⟫_ℂ
  rw [hdec, map_sum, tensor_sum_inner]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [tr_mul_comm, tr_mul_rankOne, tensor_inner_sum, Finset.sum_eq_single m]
  · rw [ContinuousLinearMap.lTensor_tmul, TensorProduct.inner_tmul, bellBasis.inner_eq_ite,
      ite_eq_left rfl, one_mul]
  · intro n _ hn
    rw [ContinuousLinearMap.lTensor_tmul, TensorProduct.inner_tmul, bellBasis.inner_eq_ite,
      ite_eq_right (Ne.symm hn), zero_mul]
  · simp

end PhysicsMath.QuantumMechanics.Channels.Teleportation
