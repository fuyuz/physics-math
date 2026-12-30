module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The derivative of the operator of a matrix, entry by entry

Pure analysis; no physical assumption is used.

## Main results
- `hasDerivAt_toEuclideanCLM`: the operator of `M t` is differentiable if every entry is
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The operator of a matrix as a sum over its entries. -/
theorem toEuclideanCLM_eq_sum (M : Matrix n n ℂ) :
    toEuclideanCLM (𝕜 := ℂ) M
      = ∑ i, ∑ j, M i j • toEuclideanCLM (𝕜 := ℂ) (Matrix.single i j 1) := by
  conv_lhs => rw [matrix_eq_sum_single M]
  simp only [map_sum, ← map_smul, smul_single, smul_eq_mul, mul_one]

/-- The operator of a matrix is differentiable if every entry is. -/
theorem hasDerivAt_toEuclideanCLM {M : ℝ → Matrix n n ℂ} {M' : Matrix n n ℂ} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun s => M s i j) (M' i j) t) :
    HasDerivAt (fun s => toEuclideanCLM (𝕜 := ℂ) (M s)) (toEuclideanCLM (𝕜 := ℂ) M') t := by
  have e : (fun s => toEuclideanCLM (𝕜 := ℂ) (M s))
      = fun s => ∑ i, ∑ j, M s i j • toEuclideanCLM (𝕜 := ℂ) (Matrix.single i j 1) :=
    funext fun s => toEuclideanCLM_eq_sum (M s)
  rw [e, toEuclideanCLM_eq_sum M']
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    (h i j).smul_const (toEuclideanCLM (𝕜 := ℂ) (Matrix.single i j (1 : ℂ)))

/-- The operator of a matrix is continuous in the entries. -/
theorem continuous_toEuclideanCLM {X : Type*} [TopologicalSpace X] {M : X → Matrix n n ℂ}
    (h : Continuous M) : Continuous fun x => toEuclideanCLM (𝕜 := ℂ) (M x) := by
  have e : (fun x => toEuclideanCLM (𝕜 := ℂ) (M x))
      = fun x => ∑ i, ∑ j, M x i j • toEuclideanCLM (𝕜 := ℂ) (Matrix.single i j 1) :=
    funext fun x => toEuclideanCLM_eq_sum (M x)
  rw [e]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (h.matrix_elem i j).smul continuous_const

end PhysicsMath.Mathematics
