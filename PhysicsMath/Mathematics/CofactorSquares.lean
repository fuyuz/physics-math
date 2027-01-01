module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.LinearCombination

/-!
# The sums of the squares of a `3 × 3` matrix and of its cofactors

For a real `3 × 3` matrix `J` with the matrix of cofactors `cof J`:
`‖J ∓ cof J‖² = ‖J‖² + ‖cof J‖² ∓ 6 det J`, so that `6 |det J| ≤ ‖J‖² + ‖cof J‖²`, with equality
only if `J = 0` or `J` is orthogonal. Pure mathematics; no physical assumption is used.

## Main definitions
- `matrixSqSum J`: the sum of the squares of the elements
- `cofactorMatrix J`: the matrix of the cofactors

## Main results
- `matrixSqSum_cofactorMatrix`: `‖cof J‖²` through the Gram matrix `J Jᵀ`
- `matrixSqSum_smul`, `cofactorMatrix_smul`: both under a rescaling of `J`
- `matrixSqSum_sub_smul_cofactorMatrix`, `six_mul_abs_det_le`
- `eq_zero_or_orthogonal_of_eq_smul_cofactorMatrix`
-/

@[expose] public section

open Matrix

namespace PhysicsMath.Mathematics

variable {J : Matrix (Fin 3) (Fin 3) ℝ} {s : ℝ}

/-- The sum `‖J‖²` of the squares of the elements. -/
def matrixSqSum (J : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := ∑ i, ∑ j, J i j ^ 2

/-- The matrix of the cofactors, the transpose of the adjugate. -/
def cofactorMatrix (J : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ := (adjugate J)ᵀ

theorem matrixSqSum_nonneg (J : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ matrixSqSum J :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

@[simp]
theorem matrixSqSum_zero : matrixSqSum 0 = 0 := by simp [matrixSqSum]

@[simp]
theorem cofactorMatrix_zero : cofactorMatrix 0 = 0 := by
  rw [cofactorMatrix, adjugate_zero, transpose_zero]

theorem matrixSqSum_smul (c : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ) :
    matrixSqSum (c • J) = c ^ 2 * matrixSqSum J := by
  simp only [matrixSqSum, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

theorem cofactorMatrix_smul (c : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ) :
    cofactorMatrix (c • J) = c ^ 2 • cofactorMatrix J := by
  rw [cofactorMatrix, cofactorMatrix, adjugate_smul, Fintype.card_fin, transpose_smul]

theorem _root_.Continuous.matrixSqSum {X : Type*} [TopologicalSpace X]
    {J : X → Matrix (Fin 3) (Fin 3) ℝ} (hJ : Continuous J) :
    Continuous fun x => PhysicsMath.Mathematics.matrixSqSum (J x) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (hJ.matrix_elem i j).pow 2

theorem _root_.Continuous.cofactorMatrix {X : Type*} [TopologicalSpace X]
    {J : X → Matrix (Fin 3) (Fin 3) ℝ} (hJ : Continuous J) :
    Continuous fun x => PhysicsMath.Mathematics.cofactorMatrix (J x) :=
  hJ.matrix_adjugate.matrix_transpose

theorem matrixSqSum_eq_trace (J : Matrix (Fin 3) (Fin 3) ℝ) :
    matrixSqSum J = (J * Jᵀ).trace := by
  simp [matrixSqSum, trace, Matrix.mul_apply, sq]

theorem matrixSqSum_eq_zero : matrixSqSum J = 0 ↔ J = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h, matrixSqSum]⟩
  ext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => sq_nonneg (J i j)).1 h i (Finset.mem_univ i)
  exact pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg
    fun j _ => sq_nonneg (J i j)).1 hi j (Finset.mem_univ j))

/-- `‖cof J‖² = ((tr G)² - tr G²)/2` with `G = J Jᵀ`: the sum of the principal `2 × 2` minors of
the Gram matrix. -/
theorem matrixSqSum_cofactorMatrix (J : Matrix (Fin 3) (Fin 3) ℝ) :
    matrixSqSum (cofactorMatrix J)
      = ((J * Jᵀ).trace ^ 2 - (J * Jᵀ * (J * Jᵀ)).trace) / 2 := by
  simp only [matrixSqSum, cofactorMatrix, adjugate_fin_three, trace_fin_three, Matrix.mul_apply,
    Fin.sum_univ_three, transpose_apply, of_apply, cons_val', cons_val, cons_val_fin_one]
  ring

/-- `‖J - s cof J‖² = ‖J‖² + s² ‖cof J‖² - 6 s det J`. -/
theorem matrixSqSum_sub_smul_cofactorMatrix (J : Matrix (Fin 3) (Fin 3) ℝ) (s : ℝ) :
    matrixSqSum (J - s • cofactorMatrix J)
      = matrixSqSum J + s ^ 2 * matrixSqSum (cofactorMatrix J) - 6 * s * J.det := by
  simp only [matrixSqSum, cofactorMatrix, adjugate_fin_three, det_fin_three,
    Fin.sum_univ_three, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, transpose_apply,
    of_apply, cons_val', cons_val, cons_val_fin_one]
  ring

theorem six_mul_abs_det_le (J : Matrix (Fin 3) (Fin 3) ℝ) :
    6 * |J.det| ≤ matrixSqSum J + matrixSqSum (cofactorMatrix J) := by
  have h1 := (matrixSqSum_nonneg _).trans_eq (matrixSqSum_sub_smul_cofactorMatrix J 1)
  have h2 := (matrixSqSum_nonneg _).trans_eq (matrixSqSum_sub_smul_cofactorMatrix J (-1))
  rcases abs_cases J.det with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

/-- **Equality**: `J = ± cof J` only for `J = 0` or an orthogonal `J` with `det J = ±1`. -/
theorem eq_zero_or_orthogonal_of_eq_smul_cofactorMatrix (hs : s ^ 2 = 1)
    (h : J = s • cofactorMatrix J) : J = 0 ∨ J * Jᵀ = 1 ∧ J.det = s := by
  have hG : J * Jᵀ = (s * J.det) • 1 := by
    have e : Jᵀ = s • adjugate J := by
      conv_lhs => rw [h]
      rw [transpose_smul, cofactorMatrix, transpose_transpose]
    rw [e, Matrix.mul_smul, mul_adjugate, smul_smul]
  have hd := congrArg det hG
  rw [det_mul, det_transpose, det_smul, det_one, mul_one, Fintype.card_fin] at hd
  have h0 : J.det ^ 2 * (s * J.det - 1) = 0 := by
    linear_combination (-1 : ℝ) * hd - s * J.det ^ 3 * hs
  rcases mul_eq_zero.1 h0 with h1 | h1
  · left
    rw [← matrixSqSum_eq_zero, matrixSqSum_eq_trace, hG, pow_eq_zero_iff two_ne_zero |>.1 h1,
      mul_zero, zero_smul, trace_zero]
  · right
    have hsd : s * J.det = 1 := sub_eq_zero.1 h1
    refine ⟨by rw [hG, hsd, one_smul], ?_⟩
    linear_combination s * hsd - J.det * hs

end PhysicsMath.Mathematics
