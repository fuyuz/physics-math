module

public import PhysicsMath.QuantumMechanics.Foundations.Examples.SpinHalf
public import PhysicsMath.QuantumMechanics.MixedStates.Basic
public import PhysicsMath.QuantumMechanics.Nonlocality.Dichotomic

/-!
# The spin along an arbitrary direction

The observable `n·σ` of a spin 1/2 for a vector `n` of `ℝ³`, and for a unit vector the measurement
with the outcomes `+1` (outcome `0`) and `-1` (outcome `1`). These are definitions; the
probabilities of the outcomes are given by the Born rule.

## Main definitions
- `pauliOp i`, `spinOp n = ∑ i, nᵢ σᵢ`, `spinMeasurement n`

## Main results
- `spinOp_mul_add_mul`: `(a·σ)(b·σ) + (b·σ)(a·σ) = 2 (a·b)`
- `tr_pauliOp_mul`: `Tr (σᵢ σⱼ) = 2 δᵢⱼ`
- `exists_spinOp_eigenstate`: there are states of spin up and down along every direction
- `born_spinMeasurement`: the probability of the outcome `a` is `(1 ± ⟨n·σ⟩)/2`
- `expectation_spinOp_of_eigen`: in an eigenstate of `m·σ` with the eigenvalue `e`, the mean of
  `n·σ` is `e (m·n)`

## References
- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, §2.1.3, §4.2
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.QuantumMechanics.Entanglement

open Foundations Foundations.SpinHalf MixedStates Nonlocality Matrix

/-- The three Pauli matrices. -/
def pauliMat : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- The Pauli operators `σx`, `σy`, `σz` on `ℂ²`. -/
noncomputable def pauliOp (i : Fin 3) : Spinor →L[ℂ] Spinor := op (pauliMat i)

/-- The spin `n·σ` along the vector `n`, in units of `ħ/2`. -/
noncomputable def spinOp (n : EuclideanSpace ℝ (Fin 3)) : Spinor →L[ℂ] Spinor :=
  ∑ i, (n i : ℂ) • pauliOp i

/-- The Pauli matrices are Hermitian. -/
theorem isHermitian_pauliMat (i : Fin 3) : (pauliMat i).IsHermitian := by
  refine Matrix.IsHermitian.ext fun j k => ?_
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [pauliMat]

/-- The Pauli operators are self-adjoint. -/
theorem isSelfAdjoint_pauliOp (i : Fin 3) : IsSelfAdjoint (pauliOp i) :=
  isSelfAdjoint_op (isHermitian_pauliMat i)

/-- The spin along `n` as the operator of a matrix. -/
theorem spinOp_eq_op (n : EuclideanSpace ℝ (Fin 3)) :
    spinOp n = op (∑ i, (n i : ℂ) • pauliMat i) := by
  rw [spinOp, op, map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm

/-- The spin along `n` is self-adjoint. -/
theorem isSelfAdjoint_spinOp (n : EuclideanSpace ℝ (Fin 3)) : IsSelfAdjoint (spinOp n) := by
  rw [spinOp_eq_op]
  refine isSelfAdjoint_op (Matrix.IsHermitian.ext fun j k => ?_)
  simp only [Matrix.sum_apply, Matrix.smul_apply, star_sum, smul_eq_mul, star_mul',
    RCLike.star_def, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← RCLike.star_def, (isHermitian_pauliMat i).apply]

/-- The trace of the operator of a matrix is the trace of the matrix. -/
theorem tr_op_eq_trace (A : Matrix (Fin 2) (Fin 2) ℂ) : tr (op A) = A.trace := by
  rw [tr, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 2) ℂ)]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ⟪EuclideanSpace.basisFun (Fin 2) ℂ j, op A (EuclideanSpace.basisFun (Fin 2) ℂ j)⟫_ℂ
    = A j j
  rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  simp [op]

/-- The Pauli operators have no trace. -/
theorem tr_pauliOp (i : Fin 3) : tr (pauliOp i) = 0 := by
  rw [pauliOp, tr_op_eq_trace]
  fin_cases i <;> simp [pauliMat, Matrix.trace_fin_two]

/-- `Tr (σᵢ σⱼ) = 2 δᵢⱼ`. -/
theorem tr_pauliOp_mul (i j : Fin 3) : tr (pauliOp i * pauliOp j) = if i = j then 2 else 0 := by
  rw [pauliOp, pauliOp, ← map_mul, tr_op_eq_trace]
  fin_cases i <;> fin_cases j <;>
    simp [pauliMat, Matrix.trace_fin_two, one_add_one_eq_two]

/-- The spin along `n` has no trace. -/
theorem tr_spinOp (n : EuclideanSpace ℝ (Fin 3)) : tr (spinOp n) = 0 := by
  rw [spinOp, tr_sum]
  simp [tr_smul, tr_pauliOp]

/-- `Tr (σᵢ (n·σ)) = 2 nᵢ`. -/
theorem tr_pauliOp_mul_spinOp (i : Fin 3) (n : EuclideanSpace ℝ (Fin 3)) :
    tr (pauliOp i * spinOp n) = 2 * n i := by
  rw [spinOp, Finset.mul_sum, tr_sum]
  simp only [mul_smul_comm, tr_smul, tr_pauliOp_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  ring

/-- `(a·σ)(b·σ) + (b·σ)(a·σ) = 2 (a·b)`. -/
theorem spinOp_mul_add_mul (a b : EuclideanSpace ℝ (Fin 3)) :
    spinOp a * spinOp b + spinOp b * spinOp a = ((2 * ⟪a, b⟫_ℝ : ℝ) : ℂ) • 1 := by
  have h1 : (1 : Spinor →L[ℂ] Spinor) = op 1 := (map_one _).symm
  have hi : ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
  rw [spinOp_eq_op a, spinOp_eq_op b, h1, ← map_mul, ← map_mul, ← map_add, ← map_smul, hi]
  congr 1
  simp only [Fin.sum_univ_three]
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [pauliMat] <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

/-- For a unit vector `n` the spin along `n` squares to one. -/
theorem spinOp_mul_self {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) :
    spinOp n * spinOp n = 1 := by
  have h := spinOp_mul_add_mul n n
  have h2 : (2 : ℂ) • (spinOp n * spinOp n) = (2 : ℂ) • 1 := by
    rw [two_smul ℂ (spinOp n * spinOp n), h, real_inner_self_eq_norm_sq, hn]
    norm_num
  exact smul_right_injective _ (two_ne_zero' ℂ) h2

/-- The measurement of the spin along the unit vector `n`, with the outcomes `+1` (`0`) and
`-1` (`1`). -/
noncomputable def spinMeasurement (n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1) :
    ProjectiveMeasurement Spinor (Fin 2) :=
  ofInvolution (spinOp n) (isSelfAdjoint_spinOp n) (spinOp_mul_self hn)

/-- The observable with the values `±1` of the spin measurement is `n·σ`. -/
theorem signed_spinMeasurement (n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1) :
    signed (spinMeasurement n hn) = spinOp n :=
  signed_ofInvolution _ _ _

/-- **The probability of the outcome `a`** in the state `ψ` is `(1 ± ⟨n·σ⟩)/2`. -/
theorem born_spinMeasurement (n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1) (ψ : State Spinor)
    (a : Fin 2) : ‖(spinMeasurement n hn).proj a ψ.vec‖ ^ 2
      = (1 + sign a * Foundations.expectation (spinOp n) ψ.vec) / 2 := by
  rw [ProjectiveMeasurement.norm_sq_proj]
  change (⟪ψ.vec, ((2⁻¹ : ℂ) • (1 + (sign a : ℂ) • spinOp n)) ψ.vec⟫_ℂ).re = _
  rw [_root_.smul_apply, _root_.add_apply, one_apply_eq_self, _root_.smul_apply, inner_smul_right,
    inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, ψ.norm_vec,
    Foundations.expectation]
  simp [Complex.mul_re]
  ring

/-- For every unit vector `n` there is a state of spin `+1` and one of spin `-1` along `n`. -/
theorem exists_spinOp_eigenstate {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) (a : Fin 2) :
    ∃ ψ : State Spinor, spinOp n ψ.vec = (sign a : ℂ) • ψ.vec := by
  set P := (spinMeasurement n hn).proj a with hP
  have hP' : P = (2⁻¹ : ℂ) • (1 + (sign a : ℂ) • spinOp n) := rfl
  have hne : P ≠ 0 := fun h => by
    have h2 : tr P = 1 := by
      have h1 : tr (1 : Spinor →L[ℂ] Spinor) = 2 := by
        change LinearMap.trace ℂ Spinor LinearMap.id = 2
        rw [LinearMap.trace_id, finrank_euclideanSpace_fin, Nat.cast_ofNat]
      have hadd : ∀ S T : Spinor →L[ℂ] Spinor, tr (S + T) = tr S + tr T := fun S T => by
        simp [tr]
      rw [hP', tr_smul, hadd, tr_smul, tr_spinOp, mul_zero, add_zero, h1]
      norm_num
    rw [h] at h2
    simp [tr] at h2
  obtain ⟨v, hv⟩ : ∃ v, P v ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (ContinuousLinearMap.ext h)
  refine ⟨⟨(‖P v‖ : ℂ)⁻¹ • P v, by
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩, ?_⟩
  have hSP : spinOp n * P = (sign a : ℂ) • P := by
    have hs : (sign a : ℂ) * (sign a : ℂ) = 1 := by exact_mod_cast sign_mul_self a
    refine ContinuousLinearMap.ext fun w => ?_
    have h2 := congrArg (fun T : Spinor →L[ℂ] Spinor => T w) (spinOp_mul_self hn)
    simp only [mul_apply_eq_comp, one_apply_eq_self] at h2
    rw [hP']
    simp only [mul_apply_eq_comp, _root_.smul_apply, _root_.add_apply, one_apply_eq_self,
      map_smul, map_add, h2, smul_add, smul_smul]
    rw [mul_left_comm, hs, mul_one, mul_comm (sign a : ℂ) 2⁻¹, add_comm]
  have h := congrArg (fun T : Spinor →L[ℂ] Spinor => T v) hSP
  simp only [mul_apply_eq_comp, _root_.smul_apply] at h
  change spinOp n ((‖P v‖ : ℂ)⁻¹ • P v) = (sign a : ℂ) • (‖P v‖ : ℂ)⁻¹ • P v
  rw [map_smul, h, smul_comm]

/-- **In an eigenstate of `m·σ`** with the eigenvalue `e = ±1`, the mean of `n·σ` is
`e (m·n)`. -/
theorem expectation_spinOp_of_eigen {m n : EuclideanSpace ℝ (Fin 3)} {ψ : State Spinor}
    {e : ℝ} (he : e ^ 2 = 1) (h : spinOp m ψ.vec = (e : ℂ) • ψ.vec) :
    Foundations.expectation (spinOp n) ψ.vec = e * ⟪m, n⟫_ℝ := by
  have hsymm : ∀ x y : Spinor, ⟪spinOp m x, y⟫_ℂ = ⟪x, spinOp m y⟫_ℂ := fun x y =>
    (isSelfAdjoint_spinOp m).isSymmetric x y
  have hreal : ⟪ψ.vec, spinOp n ψ.vec⟫_ℂ = (Foundations.expectation (spinOp n) ψ.vec : ℂ) :=
    inner_apply_eq_expectation ⟨spinOp n, isSelfAdjoint_spinOp n⟩ ψ.vec
  have h1 : ⟪ψ.vec, spinOp m (spinOp n ψ.vec)⟫_ℂ
      = e * (Foundations.expectation (spinOp n) ψ.vec : ℂ) := by
    rw [← hsymm, h, inner_smul_left, Complex.conj_ofReal, hreal]
  have h2 : ⟪ψ.vec, spinOp n (spinOp m ψ.vec)⟫_ℂ
      = e * (Foundations.expectation (spinOp n) ψ.vec : ℂ) := by
    rw [h, map_smul, inner_smul_right, hreal]
  have h3 := congrArg (fun T : Spinor →L[ℂ] Spinor => ⟪ψ.vec, T ψ.vec⟫_ℂ)
    (spinOp_mul_add_mul m n)
  simp only [_root_.add_apply, mul_apply_eq_comp, inner_add_right, h1, h2, _root_.smul_apply,
    one_apply_eq_self, inner_smul_right, inner_self_eq_norm_sq_to_K, ψ.norm_vec] at h3
  norm_num at h3
  have h4 : e * Foundations.expectation (spinOp n) ψ.vec = ⟪m, n⟫_ℝ := by
    have h5 : ((e * Foundations.expectation (spinOp n) ψ.vec : ℝ) : ℂ) = (⟪m, n⟫_ℝ : ℂ) := by
      push_cast
      linear_combination h3 / 2
    exact_mod_cast h5
  rw [← h4, ← mul_assoc, ← sq, he, one_mul]

end PhysicsMath.QuantumMechanics.Entanglement
