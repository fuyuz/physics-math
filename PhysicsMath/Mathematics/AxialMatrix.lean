module

public import Mathlib.LinearAlgebra.CrossProduct
public import PhysicsMath.Mathematics.CofactorSquares
public import PhysicsMath.Mathematics.SphereThreeFrame

/-!
# Matrices that commute with the rotations about an axis

For a unit vector `u ∈ ℝ³` the matrix `α uuᵀ + β (1 - uuᵀ) + γ K(u)`, where the rows of `K(u)` are
`u × eᵢ`, has the eigenvalue `α` on the axis and acts across it by `√(β² + γ²)` times a rotation.
Pure mathematics; no physical assumption is used.

## Main definitions
- `axialMatrix α β γ u`

## Main results
- `det_axialMatrix`, `axialMatrix_mul_transpose`, `axialMatrix_transpose_mul`
- `matrixSqSum_axialMatrix`, `matrixSqSum_cofactorMatrix_axialMatrix`
- `sum_cross_axialMatrix_sq`: the sum `∑ᵢ |k × Jᵢ|²` over the rows, for `k` across the axis
- `sq_add_sq_polar_coefficients`: `β² + γ²` for the coefficients of `frameCoefficients_polar`
- `frameCoefficients_polar`: the derivatives of `(cos f, sin f u)` in the quaternionic frame
-/

@[expose] public section

open Matrix

namespace PhysicsMath.Mathematics

variable {α β γ : ℝ} {u : Fin 3 → ℝ}

/-- The matrix `α uuᵀ + β (1 - uuᵀ) + γ K(u)`, whose `i`-th row is
`α uᵢ u + β (eᵢ - uᵢ u) + γ u × eᵢ`. -/
def axialMatrix (α β γ : ℝ) (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i => (α * u i) • u + β • (Pi.single i 1 - u i • u) + γ • (u ⨯₃ Pi.single i 1)

theorem axialMatrix_eq (α β γ : ℝ) (u : Fin 3 → ℝ) : axialMatrix α β γ u
    = !![α * u 0 ^ 2 + β * (1 - u 0 ^ 2), (α - β) * u 0 * u 1 + γ * u 2,
          (α - β) * u 0 * u 2 - γ * u 1;
        (α - β) * u 1 * u 0 - γ * u 2, α * u 1 ^ 2 + β * (1 - u 1 ^ 2),
          (α - β) * u 1 * u 2 + γ * u 0;
        (α - β) * u 2 * u 0 + γ * u 1, (α - β) * u 2 * u 1 - γ * u 0,
          α * u 2 ^ 2 + β * (1 - u 2 ^ 2)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [axialMatrix, of_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      cross_apply] <;> simp <;> ring

private theorem sum_sq_eq_one (hu : u ⬝ᵥ u = 1) : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
  simpa [dotProduct, Fin.sum_univ_three, sq] using hu

theorem det_axialMatrix (hu : u ⬝ᵥ u = 1) :
    (axialMatrix α β γ u).det = α * (β ^ 2 + γ ^ 2) := by
  rw [axialMatrix_eq, det_fin_three]
  simp only [of_apply, cons_val', cons_val, cons_val_fin_one]
  linear_combination (-β ^ 3 - β * γ ^ 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) + α * β ^ 2
    + α * γ ^ 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + 1)) * sum_sq_eq_one hu

theorem axialMatrix_mul_transpose (hu : u ⬝ᵥ u = 1) :
    axialMatrix α β γ u * (axialMatrix α β γ u)ᵀ
      = axialMatrix (α ^ 2) (β ^ 2 + γ ^ 2) 0 u := by
  have h := sum_sq_eq_one hu
  rw [axialMatrix_eq, axialMatrix_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · linear_combination ((α - β) ^ 2 * u 0 ^ 2 + γ ^ 2) * h
  · linear_combination ((α - β) ^ 2 * u 0 * u 1) * h
  · linear_combination ((α - β) ^ 2 * u 0 * u 2) * h
  · linear_combination ((α - β) ^ 2 * u 1 * u 0) * h
  · linear_combination ((α - β) ^ 2 * u 1 ^ 2 + γ ^ 2) * h
  · linear_combination ((α - β) ^ 2 * u 1 * u 2) * h
  · linear_combination ((α - β) ^ 2 * u 2 * u 0) * h
  · linear_combination ((α - β) ^ 2 * u 2 * u 1) * h
  · linear_combination ((α - β) ^ 2 * u 2 ^ 2 + γ ^ 2) * h

theorem transpose_axialMatrix (α β γ : ℝ) (u : Fin 3 → ℝ) :
    (axialMatrix α β γ u)ᵀ = axialMatrix α β (-γ) u := by
  rw [axialMatrix_eq, axialMatrix_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem axialMatrix_transpose_mul (hu : u ⬝ᵥ u = 1) :
    (axialMatrix α β γ u)ᵀ * axialMatrix α β γ u
      = axialMatrix (α ^ 2) (β ^ 2 + γ ^ 2) 0 u := by
  have h := axialMatrix_mul_transpose (α := α) (β := β) (γ := -γ) hu
  rw [transpose_axialMatrix, neg_neg, neg_sq] at h
  rw [transpose_axialMatrix]
  exact h

private theorem trace_axialMatrix (hu : u ⬝ᵥ u = 1) :
    (axialMatrix α β 0 u).trace = α + 2 * β := by
  rw [axialMatrix_eq, trace_fin_three]
  simp only [of_apply, cons_val', cons_val, cons_val_fin_one]
  linear_combination (α - β) * sum_sq_eq_one hu

theorem matrixSqSum_axialMatrix (hu : u ⬝ᵥ u = 1) :
    matrixSqSum (axialMatrix α β γ u) = α ^ 2 + 2 * (β ^ 2 + γ ^ 2) := by
  rw [matrixSqSum_eq_trace, axialMatrix_mul_transpose hu, trace_axialMatrix hu]

theorem matrixSqSum_cofactorMatrix_axialMatrix (hu : u ⬝ᵥ u = 1) :
    matrixSqSum (cofactorMatrix (axialMatrix α β γ u))
      = 2 * α ^ 2 * (β ^ 2 + γ ^ 2) + (β ^ 2 + γ ^ 2) ^ 2 := by
  rw [matrixSqSum_cofactorMatrix, axialMatrix_mul_transpose hu, trace_axialMatrix hu]
  have h := axialMatrix_mul_transpose (α := α ^ 2) (β := β ^ 2 + γ ^ 2) (γ := 0) hu
  rw [transpose_axialMatrix, neg_zero] at h
  rw [h, trace_axialMatrix hu]
  ring

/-- For `k` across the axis: `∑ᵢ |k × Jᵢ|² = |k|² (α² + β² + γ²)`, with `Jᵢ` the rows. -/
theorem sum_cross_axialMatrix_sq (hu : u ⬝ᵥ u = 1) {k : Fin 3 → ℝ} (hk : u ⬝ᵥ k = 0) :
    ∑ i, (k ⨯₃ axialMatrix α β γ u i) ⬝ᵥ (k ⨯₃ axialMatrix α β γ u i)
      = (k ⬝ᵥ k) * (α ^ 2 + β ^ 2 + γ ^ 2) := by
  set J := axialMatrix α β γ u with hJ
  have h1 : ∀ i, (k ⨯₃ J i) ⬝ᵥ (k ⨯₃ J i) = (k ⬝ᵥ k) * (J i ⬝ᵥ J i) - (J *ᵥ k) i ^ 2 := by
    intro i
    have e : (J *ᵥ k) i = k ⬝ᵥ J i := dotProduct_comm _ _
    rw [cross_dot_cross, dotProduct_comm (J i) k, e, sq]
  have h2 : ∑ i, J i ⬝ᵥ J i = α ^ 2 + 2 * (β ^ 2 + γ ^ 2) := by
    rw [← matrixSqSum_axialMatrix hu]
    simp only [matrixSqSum, dotProduct, ← sq, ← hJ]
  have h3 : ∑ i, (J *ᵥ k) i ^ 2 = (β ^ 2 + γ ^ 2) * (k ⬝ᵥ k) := by
    have e : ∑ i, (J *ᵥ k) i ^ 2 = k ⬝ᵥ ((Jᵀ * J) *ᵥ k) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      simp only [dotProduct, sq]
    have hk' : axialMatrix (α ^ 2) (β ^ 2 + γ ^ 2) 0 u *ᵥ k = (β ^ 2 + γ ^ 2) • k := by
      have h0 : u 0 * k 0 + u 1 * k 1 + u 2 * k 2 = 0 := by
        simpa [dotProduct, Fin.sum_univ_three] using hk
      rw [axialMatrix_eq]
      funext i
      fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three]
      · linear_combination ((α ^ 2 - (β ^ 2 + γ ^ 2)) * u 0) * h0
      · linear_combination ((α ^ 2 - (β ^ 2 + γ ^ 2)) * u 1) * h0
      · linear_combination ((α ^ 2 - (β ^ 2 + γ ^ 2)) * u 2) * h0
    rw [e, hJ, axialMatrix_transpose_mul hu, hk', dotProduct_smul, smul_eq_mul]
  simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, h2, h3]
  ring

/-- For `β = c s/r`, `γ = s²/r` with `c² + s² = 1`: `β² + γ² = (s/r)²`. -/
theorem sq_add_sq_polar_coefficients {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (r : ℝ) :
    (c * s / r) ^ 2 + (s ^ 2 / r) ^ 2 = (s / r) ^ 2 := by
  rw [div_pow, div_pow, div_pow, ← add_div]
  congr 1
  linear_combination s ^ 2 * h

/-- **The field `(cos f, sin f u)`**: if the derivative of the unit vector `u` in the direction `i`
is `(eᵢ - uᵢ u)/r` and that of `f` is `d uᵢ`, then the coefficients of the derivatives in the
quaternionic frame form `axialMatrix d (cos f sin f / r) (sin² f / r) u`. -/
theorem frameCoefficients_polar {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (d r : ℝ) (u : Fin 3 → ℝ) :
    frameCoefficients (Fin.cons c (s • u)) (fun i => Fin.cons (-(s * (d * u i)))
        ((c * (d * u i)) • u + (s / r) • (Pi.single i 1 - u i • u)))
      = axialMatrix d (c * s / r) (s ^ 2 / r) u := by
  rw [axialMatrix_eq]
  have e1 : (Fin.succ 1 : Fin 4) = 2 := rfl
  have e2 : (Fin.succ 2 : Fin 4) = 3 := rfl
  have h1 : ∀ (a : ℝ) (v : Fin 3 → ℝ), (Fin.cons a v : Fin 4 → ℝ) 1 = v 0 := fun _ _ => rfl
  have h2 : ∀ (a : ℝ) (v : Fin 3 → ℝ), (Fin.cons a v : Fin 4 → ℝ) 2 = v 1 := fun _ _ => rfl
  have h3 : ∀ (a : ℝ) (v : Fin 3 → ℝ), (Fin.cons a v : Fin 4 → ℝ) 3 = v 2 := fun _ _ => rfl
  ext i a
  fin_cases i <;> fin_cases a <;>
    simp [frameCoefficients, quaternionFrame, dotProduct, Fin.sum_univ_four, h1, h2, h3]
  · linear_combination (d * u 0 * u 0) * h
  · linear_combination (d * u 0 * u 1) * h
  · linear_combination (d * u 0 * u 2) * h
  · linear_combination (d * u 1 * u 0) * h
  · linear_combination (d * u 1 * u 1) * h
  · linear_combination (d * u 1 * u 2) * h
  · linear_combination (d * u 2 * u 0) * h
  · linear_combination (d * u 2 * u 1) * h
  · linear_combination (d * u 2 * u 2) * h

end PhysicsMath.Mathematics
