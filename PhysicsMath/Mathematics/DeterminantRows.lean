module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The derivative of a determinant, row by row

Pure analysis; no physical assumption is used.

## Main results
- `hasDerivAt_det_updateRow`: `(det M)' = ∑ᵢ det (M with the row i replaced by Mᵢ')`
- `contDiff_det_of_entries`
-/

@[expose] public section

open Matrix
open scoped ContDiff

namespace PhysicsMath.Mathematics

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The derivative of a determinant is the sum of the determinants with one row differentiated. -/
theorem hasDerivAt_det_updateRow {M : ℝ → Matrix n n ℝ} {M' : Matrix n n ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun s => M s i j) (M' i j) t) :
    HasDerivAt (fun s => (M s).det) (∑ i, ((M t).updateRow i (M' i)).det) t := by
  have hdet : ∀ A : Matrix n n ℝ,
      A.det = ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A i (σ i) := by
    intro A
    rw [← det_transpose, det_apply']
    rfl
  have hs : HasDerivAt (fun s => ∑ σ : Equiv.Perm n,
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M s i (σ i))
      (∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℝ)
        * ∑ i, (∏ j ∈ Finset.univ.erase i, M t j (σ j)) • M' i (σ i)) t :=
    HasDerivAt.fun_sum fun σ _ =>
      (HasDerivAt.fun_finsetProd fun i _ => h i (σ i)).const_mul _
  rw [funext fun s => hdet (M s)]
  refine hs.congr_deriv ?_
  have hprod : ∀ (σ : Equiv.Perm n) (i : n),
      ∏ j, (M t).updateRow i (M' i) j (σ j)
        = (∏ j ∈ Finset.univ.erase i, M t j (σ j)) * M' i (σ i) := by
    intro σ i
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), updateRow_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [updateRow_ne (Finset.ne_of_mem_erase hj)]
  simp only [hdet ((M t).updateRow _ _), hprod, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- A determinant of `Cᵏ` functions is `Cᵏ`. -/
theorem contDiff_det_of_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ∞ω}
    {M : E → Matrix n n ℝ} (h : ∀ i j, ContDiff ℝ k fun x => M x i j) :
    ContDiff ℝ k fun x => (M x).det := by
  simp only [det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => h _ i)

end PhysicsMath.Mathematics
