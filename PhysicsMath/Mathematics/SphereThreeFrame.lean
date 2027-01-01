module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The quaternionic frame of the three-sphere

For `v ∈ ℝ⁴` the three vectors `quaternionFrame v a` (the products of `v` with the three
imaginary units) are orthogonal to `v` and to each other and have the length of `v`. On the unit
sphere they are an orthonormal frame of the tangent space: the three-sphere is parallelizable.
Pure mathematics; no physical assumption is used.

## Main definitions
- `quaternionFrame v`: the three vectors
- `frameMatrix v`: the `4 × 4` matrix with the rows `v` and the frame

## Main results
- `frameMatrix_mul_transpose`, `frameMatrix_transpose_mul`, `det_frameMatrix`
- `sum_dotProduct_quaternionFrame`: the frame spans the orthogonal complement of `v`
- `frameCoefficients_mul_transpose`, `det_frameCoefficients`: the coefficients `J` of three tangent
  vectors in the frame have `J Jᵀ` equal to the Gram matrix and `det J = det (v, p₁, p₂, p₃)`
-/

@[expose] public section

open Matrix

namespace PhysicsMath.Mathematics

/-- The products of `v = (v₀, v₁, v₂, v₃)` with the three imaginary units of the quaternions. -/
def quaternionFrame (v : Fin 4 → ℝ) : Fin 3 → Fin 4 → ℝ :=
  ![![-v 1, v 0, -v 3, v 2], ![-v 2, v 3, v 0, -v 1], ![-v 3, -v 2, v 1, v 0]]

/-- The matrix with the rows `v` and `quaternionFrame v a`. -/
def frameMatrix (v : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of (Fin.cons v (quaternionFrame v))

theorem frameMatrix_eq (v : Fin 4 → ℝ) :
    frameMatrix v = !![v 0, v 1, v 2, v 3; -v 1, v 0, -v 3, v 2; -v 2, v 3, v 0, -v 1;
      -v 3, -v 2, v 1, v 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem frameMatrix_mul_transpose (v : Fin 4 → ℝ) :
    frameMatrix v * (frameMatrix v)ᵀ = (v ⬝ᵥ v) • 1 := by
  rw [frameMatrix_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, dotProduct, Fin.sum_univ_four] <;> ring

theorem frameMatrix_transpose_mul (v : Fin 4 → ℝ) :
    (frameMatrix v)ᵀ * frameMatrix v = (v ⬝ᵥ v) • 1 := by
  rw [frameMatrix_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, dotProduct, Fin.sum_univ_four] <;> ring

theorem det_frameMatrix (v : Fin 4 → ℝ) : (frameMatrix v).det = (v ⬝ᵥ v) ^ 2 := by
  rw [frameMatrix_eq]
  simp [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, dotProduct]
  ring

/-- `∑ₐ (eₐ·p)(eₐ·q) = |v|² p·q - (v·p)(v·q)`. -/
theorem sum_dotProduct_quaternionFrame (v p q : Fin 4 → ℝ) :
    ∑ a, (quaternionFrame v a ⬝ᵥ p) * (quaternionFrame v a ⬝ᵥ q)
      = (v ⬝ᵥ v) * (p ⬝ᵥ q) - (v ⬝ᵥ p) * (v ⬝ᵥ q) := by
  simp only [quaternionFrame, dotProduct, Fin.sum_univ_three, Fin.sum_univ_four, cons_val]
  ring

/-- The coefficients `J i a = eₐ(v) · pᵢ` of three vectors in the frame at `v`. -/
def frameCoefficients (v : Fin 4 → ℝ) (p : Fin 3 → Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i a => quaternionFrame v a ⬝ᵥ p i

variable {v : Fin 4 → ℝ} {p : Fin 3 → Fin 4 → ℝ}

/-- `J Jᵀ` is the Gram matrix of the three tangent vectors. -/
theorem frameCoefficients_mul_transpose (hv : v ⬝ᵥ v = 1) (hp : ∀ i, v ⬝ᵥ p i = 0) :
    frameCoefficients v p * (frameCoefficients v p)ᵀ = Matrix.of fun i j => p i ⬝ᵥ p j := by
  ext i j
  have h := sum_dotProduct_quaternionFrame v (p i) (p j)
  rw [hv, hp, zero_mul, sub_zero, one_mul] at h
  simpa [Matrix.mul_apply, frameCoefficients] using h

/-- `det J = det (v, p₁, p₂, p₃)` at a unit vector. -/
theorem det_frameCoefficients (hv : v ⬝ᵥ v = 1) :
    (frameCoefficients v p).det = (Matrix.of (Fin.cons v p)).det := by
  set N : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (Fin.cons v p) with hN
  have hvF : ∀ a, v ⬝ᵥ quaternionFrame v a = 0 := by
    intro a
    fin_cases a <;> simp [quaternionFrame, dotProduct, Fin.sum_univ_four] <;> ring
  have h0 : ∀ j, (N * (frameMatrix v)ᵀ) 0 j = if j = 0 then 1 else 0 := by
    intro j
    change v ⬝ᵥ frameMatrix v j = _
    refine Fin.cases ?_ (fun a => ?_) j
    · exact hv
    · rw [ite_eq_right (Fin.succ_ne_zero a)]
      exact hvF a
  have hs : (N * (frameMatrix v)ᵀ).submatrix Fin.succ Fin.succ = frameCoefficients v p := by
    ext i a
    change p i ⬝ᵥ quaternionFrame v a = quaternionFrame v a ⬝ᵥ p i
    exact dotProduct_comm _ _
  have h : (N * (frameMatrix v)ᵀ).det = (frameCoefficients v p).det := by
    rw [det_succ_row_zero, Fin.sum_univ_succ]
    simp [h0, Fin.succ_ne_zero, hs]
  rw [det_mul, det_transpose, det_frameMatrix, hv, one_pow, mul_one] at h
  exact h.symm

end PhysicsMath.Mathematics
