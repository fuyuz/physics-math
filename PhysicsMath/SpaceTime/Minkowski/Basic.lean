module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Minkowski space

Four-vectors and the Minkowski inner product. This file contains only definitions and algebra; it
does not assume anything about nature.

## Conventions
- Components are numbered `0, 1, 2, 3`, and `x 0 = c t` is the time component in units of length.
- Vectors are given by their contravariant components `x^μ`.
- The signature is `(+, -, -, -)`.

The norm that Lean puts on `FourVector` is the maximum norm of the components. It only serves to
define limits and derivatives and has no physical meaning.

## Main definitions
- `FourVector`: events and four-vectors
- `metricSign`: the diagonal entries `η_μμ` of the metric
- `minkowski`: the Minkowski inner product
- `minkowskiMatrix`: the matrix `η` of the metric

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §2, §6
-/

@[expose] public section

open scoped Matrix

namespace PhysicsMath.SpaceTime.Minkowski

/-- An event `(ct, x, y, z)`, or a four-vector with contravariant components. -/
abbrev FourVector := Fin 4 → ℝ

/-- The diagonal entries `η_μμ = (1, -1, -1, -1)` of the Minkowski metric. -/
def metricSign : Fin 4 → ℝ := ![1, -1, -1, -1]

theorem metricSign_mul_self (μ : Fin 4) : metricSign μ * metricSign μ = 1 := by
  fin_cases μ <;> simp [metricSign]

/-- The Minkowski inner product `u · v = ∑ η_μμ u^μ v^μ`. -/
def minkowski : LinearMap.BilinForm ℝ FourVector :=
  LinearMap.mk₂ ℝ (fun u v => ∑ μ, metricSign μ * u μ * v μ)
    (fun u u' v => by simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun c u v => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring)
    (fun u v v' => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c u v => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring)

/-- `u · v = ∑ η_μμ u^μ v^μ`. -/
theorem minkowski_eq_sum (u v : FourVector) :
    minkowski u v = ∑ μ, metricSign μ * u μ * v μ := rfl

/-- `u · v = u⁰v⁰ - u¹v¹ - u²v² - u³v³`. -/
theorem minkowski_apply (u v : FourVector) :
    minkowski u v = u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3 := by
  rw [minkowski_eq_sum, Fin.sum_univ_four]
  simp [metricSign]
  ring

/-- The Minkowski inner product is symmetric. -/
theorem minkowski_comm (u v : FourVector) : minkowski u v = minkowski v u := by
  rw [minkowski_apply, minkowski_apply]
  ring

/-- The Minkowski inner product is a symmetric bilinear form. -/
theorem minkowski_isSymm : LinearMap.BilinForm.IsSymm minkowski :=
  ⟨minkowski_comm⟩

/-- The Minkowski matrix `η = diag(1, -1, -1, -1)`. -/
def minkowskiMatrix : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal metricSign

/-- `η` is symmetric. -/
theorem minkowskiMatrix_isSymm : minkowskiMatrix.IsSymm := Matrix.diagonal_transpose _

/-- `η² = 1`. -/
theorem minkowskiMatrix_mul_self : minkowskiMatrix * minkowskiMatrix = 1 := by
  rw [minkowskiMatrix, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext μ
  fin_cases μ <;> simp [metricSign]

/-- `η` is its own inverse. -/
theorem minkowskiMatrix_inv : minkowskiMatrix⁻¹ = minkowskiMatrix :=
  Matrix.inv_eq_right_inv minkowskiMatrix_mul_self

/-- The determinant of `η` does not vanish. -/
theorem minkowskiMatrix_det_ne_zero : minkowskiMatrix.det ≠ 0 :=
  (Matrix.isUnit_det_of_right_inverse minkowskiMatrix_mul_self).ne_zero

/-- `u · v = uᵀ η v`. -/
theorem minkowski_eq_dotProduct (u v : FourVector) :
    minkowski u v = u ⬝ᵥ (minkowskiMatrix *ᵥ v) := by
  simp only [minkowski_eq_sum, dotProduct, minkowskiMatrix, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun _ _ => by ring

end PhysicsMath.SpaceTime.Minkowski
