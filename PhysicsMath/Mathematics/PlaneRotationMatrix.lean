module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Conjugation by `2 × 2` matrices and rotations of the plane

Pure algebra; no physical assumption is used.

## Main results
- `exists_rotation_eq`: an orthogonal matrix with determinant one is `[[c, -s], [s, c]]`
- `conj_fin_two`: `R H Rᵀ` in components
-/

@[expose] public section

open scoped Matrix

namespace PhysicsMath.Mathematics

open Matrix

/-- A rotation of the plane is `[[c, -s], [s, c]]` with `c² + s² = 1`. -/
theorem exists_rotation_eq {R : Matrix (Fin 2) (Fin 2) ℝ} (hR : Rᵀ * R = 1) (hd : R.det = 1) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ R = !![c, -s; s, c] := by
  have h := mem_specialOrthogonalGroup_fin_two_iff.1
    (mem_specialOrthogonalGroup_iff.2 ⟨(mem_orthogonalGroup_iff' (Fin 2) ℝ).2 hR, hd⟩)
  obtain ⟨ha, hb, hc⟩ := h
  refine ⟨R 0 0, R 1 0, by rw [hb, neg_sq] at hc; exact hc, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [← ha, hb]

/-- The conjugation of a matrix by a `2 × 2` matrix, in components. -/
theorem conj_fin_two (p q r t : ℝ) (H : Matrix (Fin 2) (Fin 2) ℝ) :
    !![p, q; r, t] * H * !![p, q; r, t]ᵀ
      = !![p * p * H 0 0 + p * q * (H 0 1 + H 1 0) + q * q * H 1 1,
          p * r * H 0 0 + p * t * H 0 1 + q * r * H 1 0 + q * t * H 1 1;
        p * r * H 0 0 + q * r * H 0 1 + p * t * H 1 0 + q * t * H 1 1,
          r * r * H 0 0 + r * t * (H 0 1 + H 1 0) + t * t * H 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, of_apply, cons_val',
      cons_val_zero, cons_val_fin_one, cons_val_one, Fin.zero_eta, Fin.mk_one] <;> ring

end PhysicsMath.Mathematics
