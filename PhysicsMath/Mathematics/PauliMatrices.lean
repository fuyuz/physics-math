module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# The Pauli matrices

The three Hermitian `2 × 2` matrices `σ_x`, `σ_y`, `σ_z` and their products. Pure mathematics;
no physical assumption is used.

## Main definitions
- `pauliSigma i`: the `i`-th Pauli matrix

## Main results
- `pauliSigma_mul_self`, `pauliSigma_anticomm`: `σ_i σ_j + σ_j σ_i = 2 δ_ij`
- `pauliSigma_zero_mul_one` and its companions: `σ_x σ_y = i σ_z`, cyclically
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix Complex
open scoped ComplexConjugate

/-- The Pauli matrices `σ_x`, `σ_y`, `σ_z`, numbered `0, 1, 2`. -/
def pauliSigma : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -I; I, 0], !![1, 0; 0, -1]]

theorem isHermitian_pauliSigma (i : Fin 3) : (pauliSigma i).IsHermitian := by
  refine Matrix.IsHermitian.ext fun a b => ?_
  fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [pauliSigma]

@[simp]
theorem conjTranspose_pauliSigma (i : Fin 3) : (pauliSigma i)ᴴ = pauliSigma i :=
  isHermitian_pauliSigma i

@[simp]
theorem pauliSigma_mul_self (i : Fin 3) : pauliSigma i * pauliSigma i = 1 := by
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [pauliSigma, Matrix.mul_apply, Fin.sum_univ_two]

/-- `σ_x σ_y = i σ_z`. -/
theorem pauliSigma_zero_mul_one : pauliSigma 0 * pauliSigma 1 = I • pauliSigma 2 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauliSigma, Matrix.mul_apply, Fin.sum_univ_two]

/-- `σ_y σ_x = -i σ_z`. -/
theorem pauliSigma_one_mul_zero : pauliSigma 1 * pauliSigma 0 = -(I • pauliSigma 2) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauliSigma, Matrix.mul_apply, Fin.sum_univ_two]

/-- `σ_y σ_z = i σ_x`. -/
theorem pauliSigma_one_mul_two : pauliSigma 1 * pauliSigma 2 = I • pauliSigma 0 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauliSigma, Matrix.mul_apply, Fin.sum_univ_two]

/-- `σ_z σ_y = -i σ_x`. -/
theorem pauliSigma_two_mul_one : pauliSigma 2 * pauliSigma 1 = -(I • pauliSigma 0) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauliSigma, Matrix.mul_apply, Fin.sum_univ_two]

/-- `σ_z σ_x = i σ_y`. -/
theorem pauliSigma_two_mul_zero : pauliSigma 2 * pauliSigma 0 = I • pauliSigma 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauliSigma, Matrix.mul_apply, Fin.sum_univ_two]

/-- `σ_x σ_z = -i σ_y`. -/
theorem pauliSigma_zero_mul_two : pauliSigma 0 * pauliSigma 2 = -(I • pauliSigma 1) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauliSigma, Matrix.mul_apply, Fin.sum_univ_two]

/-- `σ_i σ_j + σ_j σ_i = 2 δ_ij`. -/
theorem pauliSigma_anticomm (i j : Fin 3) :
    pauliSigma i * pauliSigma j + pauliSigma j * pauliSigma i
      = if i = j then 2 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [pauliSigma_zero_mul_one, pauliSigma_one_mul_zero, pauliSigma_one_mul_two,
      pauliSigma_two_mul_one, pauliSigma_two_mul_zero, pauliSigma_zero_mul_two, one_add_one_eq_two]

/-- `σ_x` and `σ_z` are real, `σ_y` is purely imaginary. -/
theorem map_conj_pauliSigma (i : Fin 3) :
    (pauliSigma i).map conj = if i = 1 then -pauliSigma i else pauliSigma i := by
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [pauliSigma]

end PhysicsMath.Mathematics
