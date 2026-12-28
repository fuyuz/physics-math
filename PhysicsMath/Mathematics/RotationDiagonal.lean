module

public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Diagonalization of symmetric matrices by rotations

A real symmetric `3 × 3` matrix is diagonal in a suitably rotated frame: the diagonalizing
orthogonal matrix can be taken with determinant one. Pure linear algebra; no physical assumption
is used.

## Main results
- `exists_rotation_diagonal`
-/

@[expose] public section

open scoped Matrix

namespace PhysicsMath.Mathematics

/-- A symmetric matrix is diagonal in a suitably rotated frame. -/
theorem exists_rotation_diagonal {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.IsSymm) :
    ∃ (R : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ),
      Rᵀ * R = 1 ∧ R.det = 1 ∧ S = R * Matrix.diagonal d * Rᵀ := by
  have hH : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hS
  set U : Matrix (Fin 3) (Fin 3) ℝ := (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) with hU
  have hUU : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hspec : S = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    rfl
  have hdet : U.det * U.det = 1 := by
    simpa [Matrix.det_mul, Matrix.det_transpose] using congrArg Matrix.det hUU
  rcases mul_self_eq_one_iff.1 hdet with h | h
  · exact ⟨U, hH.eigenvalues, hUU, h, hspec⟩
  · refine ⟨-U, hH.eigenvalues, by simpa using hUU, ?_, by simpa using hspec⟩
    rw [Matrix.det_neg, h]
    norm_num

end PhysicsMath.Mathematics
