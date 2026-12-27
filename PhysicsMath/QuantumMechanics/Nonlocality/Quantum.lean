module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import PhysicsMath.QuantumMechanics.Composite.Measurement
public import PhysicsMath.QuantumMechanics.MixedStates.Born
public import PhysicsMath.QuantumMechanics.Nonlocality.Dichotomic
public import PhysicsMath.QuantumMechanics.Nonlocality.Local

/-!
# Quantum correlations

## Main results
- `IsQuantumModel.isBehaviour`, `IsQuantumModel.isNoSignalling`: quantum implies no-signalling,
  for pure and mixed states
- `isQuantumModel_ofState`: the Born rule for a pure state gives a quantum model
- `IsLocal.isQuantum`: every local behaviour is a quantum behaviour
- `IsQuantumModel.correlator_eq`: `E(x, y) = Tr (ρ (S x ⊗ T y))` for outcomes `±1`

## References
- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, §2.4.3, §2.6
- R. F. Werner, Phys. Rev. A 40, 4277 (1989)
-/

@[expose] public section

open scoped TensorProduct InnerProductSpace ComplexOrder

namespace PhysicsMath.QuantumMechanics.Nonlocality

open Foundations Composite MixedStates

section Expectation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]

omit [FiniteDimensional ℂ H] in
/-- The expectation value of a positive operator in a density operator is nonnegative. -/
theorem expectation_nonneg (ρ : DensityOperator H) {T : H →L[ℂ] H} (hT : 0 ≤ T) :
    0 ≤ ρ.expectation T := by
  obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hT
  have h : tr (ρ.op * (star S * S)) = tr (S * ρ.op * star S) := by
    rw [← mul_assoc, tr_mul_comm, mul_assoc]
  have hpos : (S * ρ.op * star S).IsPositive := by
    have := ρ.isPositive.conj_adjoint S
    rwa [← ContinuousLinearMap.star_eq_adjoint] at this
  rw [DensityOperator.expectation, h]
  exact (Complex.nonneg_iff.mp
    (ContinuousLinearMap.isPositive_toLinearMap_iff _ |>.mpr hpos).trace_nonneg).1

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
/-- The expectation value is additive. -/
theorem expectation_add (ρ : DensityOperator H) (S T : H →L[ℂ] H) :
    ρ.expectation (S + T) = ρ.expectation S + ρ.expectation T := by
  simp [DensityOperator.expectation, tr, mul_add]

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
/-- The expectation value respects differences. -/
theorem expectation_sub (ρ : DensityOperator H) (S T : H →L[ℂ] H) :
    ρ.expectation (S - T) = ρ.expectation S - ρ.expectation T := by
  simp [DensityOperator.expectation, tr, mul_sub]

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
/-- The expectation value is homogeneous for real factors. -/
theorem expectation_smul (ρ : DensityOperator H) (c : ℝ) (T : H →L[ℂ] H) :
    ρ.expectation ((c : ℂ) • T) = c * ρ.expectation T := by
  simp [DensityOperator.expectation, tr]

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
/-- The expectation value of a finite sum. -/
theorem expectation_sum (ρ : DensityOperator H) {ι : Type*} (s : Finset ι)
    (T : ι → H →L[ℂ] H) : ρ.expectation (∑ i ∈ s, T i) = ∑ i ∈ s, ρ.expectation (T i) := by
  simp [DensityOperator.expectation, Finset.mul_sum, tr_sum]

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
/-- The expectation value of `1` is `1`. -/
theorem expectation_one [FiniteDimensional ℂ H] (ρ : DensityOperator H) :
    ρ.expectation 1 = 1 := by
  simp [DensityOperator.expectation, ρ.tr_op]

end Expectation

variable {H₁ H₂ : Type*}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
  [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
  [CompleteSpace H₂]
variable {A B X Y : Type*} [Fintype A] [Fintype B]

/-- **The Born rule for a pure state gives a quantum model.** -/
theorem isQuantumModel_ofState (ψ : State (H₁ ⊗[ℂ] H₂))
    (M : X → ProjectiveMeasurement H₁ A) (N : Y → ProjectiveMeasurement H₂ B)
    (J : X → Y → ProjectiveMeasurement (H₁ ⊗[ℂ] H₂) (A × B))
    (hJ : ∀ x y, IsJointLocalMeasurement (M x) (N y) (J x y)) {p : Behaviour A B X Y}
    (hp : ∀ x y, IsBornDistribution (J x y) ψ (fun k => p k.1 k.2 x y)) :
    IsQuantumModel (DensityOperator.ofState ψ) M N p :=
  ⟨fun x y => ⟨J x y, hJ x y, fun a b => by
    rw [DensityOperator.expectation_ofState_proj, ← (hp x y).born]⟩⟩

namespace IsQuantumModel

variable {ρ : DensityOperator (H₁ ⊗[ℂ] H₂)} {M : X → ProjectiveMeasurement H₁ A}
  {N : Y → ProjectiveMeasurement H₂ B} {p : Behaviour A B X Y}

/-- The probabilities are the expectation values of `P a ⊗ Q b`. -/
theorem eq_expectation (h : IsQuantumModel ρ M N p) (a : A) (b : B) (x : X) (y : Y) :
    p a b x y = ρ.expectation (TensorProduct.mapL ((M x).proj a) ((N y).proj b)) := by
  obtain ⟨J, hJ, hp⟩ := h.born x y
  rw [hp, hJ.proj_eq]

/-- A quantum model consists of probability distributions. -/
theorem isBehaviour (h : IsQuantumModel ρ M N p) : IsBehaviour p where
  nonneg a b x y := by
    obtain ⟨J, -, hp⟩ := h.born x y
    rw [hp]
    exact expectation_nonneg ρ (J.isStarProjection _).nonneg
  sum_eq_one x y := by
    obtain ⟨J, -, hp⟩ := h.born x y
    simp only [hp]
    rw [← Fintype.sum_prod_type (fun k => ρ.expectation (J.proj k)), ← expectation_sum,
      J.sum_proj, expectation_one]

/-- The marginal of the first party is `Tr (ρ (P a ⊗ 1))`. -/
theorem marginalFst_eq (h : IsQuantumModel ρ M N p) (a : A) (x : X) (y : Y) :
    marginalFst p a x y = ρ.expectation (((M x).proj a).rTensor H₂) := by
  obtain ⟨J, hJ, hp⟩ := h.born x y
  simp only [marginalFst, hp]
  rw [← expectation_sum, hJ.sum_proj_snd]

/-- The marginal of the second party is `Tr (ρ (1 ⊗ Q b))`. -/
theorem marginalSnd_eq (h : IsQuantumModel ρ M N p) (b : B) (x : X) (y : Y) :
    marginalSnd p b x y = ρ.expectation (((N y).proj b).lTensor H₁) := by
  obtain ⟨J, hJ, hp⟩ := h.born x y
  simp only [marginalSnd, hp]
  rw [← expectation_sum, hJ.sum_proj_fst]

/-- **Quantum implies no-signalling.** -/
theorem isNoSignalling (h : IsQuantumModel ρ M N p) : IsNoSignalling p :=
  ⟨fun a x y y' => by rw [h.marginalFst_eq, h.marginalFst_eq],
    fun b x x' y => by rw [h.marginalSnd_eq, h.marginalSnd_eq]⟩

/-- **The correlator of a quantum model** is the expectation value of the product of the two
observables with the values `±1`. -/
theorem correlator_eq {M : X → ProjectiveMeasurement H₁ (Fin 2)}
    {N : Y → ProjectiveMeasurement H₂ (Fin 2)} {p : Behaviour (Fin 2) (Fin 2) X Y}
    (h : IsQuantumModel ρ M N p) (x : X) (y : Y) :
    correlator p x y = ρ.expectation (TensorProduct.mapL (signed (M x)) (signed (N y))) := by
  have key : TensorProduct.mapL (signed (M x)) (signed (N y))
      = ∑ a, ∑ b, ((sign a * sign b : ℝ) : ℂ)
          • TensorProduct.mapL ((M x).proj a) ((N y).proj b) := by
    simp only [signed, Fin.sum_univ_two, sign_zero, sign_one, sub_eq_add_neg,
      TensorProduct.mapL_add_left, TensorProduct.mapL_add_right, ← neg_one_smul ℂ ((M x).proj 1),
      ← neg_one_smul ℂ ((N y).proj 1), TensorProduct.mapL_smul_left,
      TensorProduct.mapL_smul_right]
    push_cast
    module
  rw [key, correlator, expectation_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [expectation_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [expectation_smul, h.eq_expectation]

end IsQuantumModel

/-- A quantum behaviour consists of probability distributions. -/
theorem IsQuantum.isBehaviour {p : Behaviour A B X Y} (h : IsQuantum p) : IsBehaviour p := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ρ, M, N, h⟩ := h
  exact h.isBehaviour

/-- **Quantum implies no-signalling.** -/
theorem IsQuantum.isNoSignalling {p : Behaviour A B X Y} (h : IsQuantum p) :
    IsNoSignalling p := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ρ, M, N, h⟩ := h
  exact h.isNoSignalling

/-! ## Local behaviours are quantum -/

section Classical

variable {n : ℕ} {A : Type*} [Fintype A] [DecidableEq A]

/-- The measurement on `ℂⁿ` that reads off the value `f k` of the basis state `k`. -/
noncomputable def readOut (f : Fin n → A) :
    ProjectiveMeasurement (EuclideanSpace ℂ (Fin n)) A where
  proj a := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
    (Matrix.diagonal fun k => if f k = a then 1 else 0)
  isStarProjection a := by
    refine (show IsStarProjection (Matrix.diagonal fun k => if f k = a then (1 : ℂ) else 0)
      from ⟨?_, ?_⟩).map (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ))
    · rw [IsIdempotentElem, Matrix.diagonal_mul_diagonal]
      congr 1
      funext j
      split <;> simp
    · rw [isSelfAdjoint_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
      congr 1
      funext j
      simp only [Pi.star_apply]
      split <;> simp
  sum_proj := by
    rw [← map_sum, ← map_one (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ))]
    congr 1
    ext i j
    rw [Matrix.sum_apply]
    by_cases h : i = j
    · subst h
      simp
    · simp [h]

/-- The basis state `k` of `ℂⁿ`. -/
noncomputable def basisState (k : Fin n) : State (EuclideanSpace ℂ (Fin n)) :=
  ⟨EuclideanSpace.single k 1, by simp⟩

/-- In the basis state `k` the value `f k` is read off with certainty. -/
theorem norm_sq_readOut (f : Fin n → A) (a : A) (k : Fin n) :
    ‖(readOut f).proj a (basisState k).vec‖ ^ 2 = if f k = a then 1 else 0 := by
  have h : (readOut f).proj a (basisState k).vec
      = (if f k = a then (1 : ℂ) else 0) • (basisState k).vec := by
    ext i
    change (Matrix.diagonal (fun k => if f k = a then (1 : ℂ) else 0)).mulVec (Pi.single k 1) i = _
    rw [Matrix.mulVec_diagonal]
    by_cases hi : i = k
    · subst hi
      split <;> simp [basisState]
    · by_cases hk : f k = a <;> simp [basisState, hi, hk]
  rw [h, norm_smul, (basisState k).norm_vec]
  split <;> simp

end Classical

variable [Fintype X] [Fintype Y] [DecidableEq A] [DecidableEq B] [DecidableEq X] [DecidableEq Y]

/-- **Every local behaviour is quantum**: the hidden variable is stored as a classical mixture of
pairs of basis states, and each party reads off its answer. -/
theorem IsLocal.isQuantum {p : Behaviour A B X Y} (h : IsLocal p) : IsQuantum p := by
  obtain ⟨q, hq⟩ := isLocal_iff_exists_weights.mp h
  let e := Fintype.equivFin ((X → A) × (Y → B))
  let ρ := DensityOperator.mix (fun k => q (e.symm k)) (fun k => hq.nonneg _)
    (by rw [Equiv.sum_comp e.symm q, hq.sum_eq_one])
    (fun k => DensityOperator.ofState (tmulState (basisState k) (basisState k)))
  let M := fun x => readOut fun k => (e.symm k).1 x
  let N := fun y => readOut fun k => (e.symm k).2 y
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ρ, M, N,
    ⟨fun x y => ⟨jointMeasurement (M x) (N y), isJointLocalMeasurement_jointMeasurement _ _,
      fun a b => ?_⟩⟩⟩
  rw [DensityOperator.expectation_mix, hq.eq_sum,
    ← Equiv.sum_comp e.symm fun s => q s * deterministic s.1 s.2 a b x y]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [DensityOperator.expectation_ofState_proj]
  change _ = q (e.symm k) * ‖TensorProduct.mapL ((M x).proj a) ((N y).proj b)
    ((basisState k).vec ⊗ₜ[ℂ] (basisState k).vec)‖ ^ 2
  rw [TensorProduct.mapL_tmul, TensorProduct.norm_tmul, mul_pow, norm_sq_readOut,
    norm_sq_readOut, deterministic]

end PhysicsMath.QuantumMechanics.Nonlocality
