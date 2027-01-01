module

public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# The trace of the square of a matrix from its characteristic polynomial

`Tr A²` is the sum of the squares of the roots of the characteristic polynomial of `A`, also when
`A` is not diagonalizable. Pure algebra; no physical assumption is used.

## Main results
- `charpoly_mul_self_eq_prod`, `trace_mul_self_eq_sum_roots_sq`
-/

@[expose] public section

open Matrix Polynomial

namespace PhysicsMath.Mathematics

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The characteristic polynomial of `A²` has the squares of the roots of that of `A`. -/
theorem charpoly_mul_self_eq_prod (A : Matrix m m ℂ) :
    (A * A).charpoly = (A.charpoly.roots.map fun l => X - C (l ^ 2)).prod := by
  have hA := (IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic A.charpoly_monic
  have hcard : A.charpoly.roots.card = Fintype.card m :=
    (IsAlgClosed.card_roots_eq_natDegree).trans (charpoly_natDegree_eq_dim A)
  have key : ∀ x : ℂ, (A * A).charpoly.eval (x ^ 2)
      = (A.charpoly.roots.map fun l => x ^ 2 - l ^ 2).prod := fun x => by
    have hev : ∀ y : ℂ, (scalar m y - A).det = (A.charpoly.roots.map fun l => y - l).prod := by
      intro y
      rw [← eval_charpoly]
      conv_lhs => rw [hA]
      rw [eval_multiset_prod, Multiset.map_map]
      simp
    have h1 : scalar m (x ^ 2) - A * A = (scalar m x - A) * (scalar m x + A) := by
      have hc : scalar m x * A = A * scalar m x := (scalar_commute x (Commute.all x) A).eq
      rw [sub_mul, mul_add, mul_add, hc, ← map_mul, ← sq x]
      abel
    have h2 : scalar m x + A = -(scalar m (-x) - A) := by
      rw [map_neg]
      abel
    rw [eval_charpoly, h1, det_mul, h2, det_neg, hev, hev, ← hcard]
    have h3 : (-1 : ℂ) ^ A.charpoly.roots.card * (A.charpoly.roots.map fun l => -x - l).prod
        = (A.charpoly.roots.map fun l => x + l).prod := by
      rw [← Multiset.card_map (fun l => -x - l), ← Multiset.prod_map_neg, Multiset.map_map]
      exact congrArg _ (Multiset.map_congr rfl fun l _ => by simp [add_comm])
    rw [h3, ← Multiset.prod_map_mul]
    exact congrArg _ (Multiset.map_congr rfl fun l _ => by ring)
  refine Polynomial.funext fun y => ?_
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq y two_pos
  rw [← hx, key, eval_multiset_prod, Multiset.map_map]
  simp

/-- **`Tr A²` is the sum of the squares of the eigenvalues**, counted with multiplicity. -/
theorem trace_mul_self_eq_sum_roots_sq (A : Matrix m m ℂ) :
    (A * A).trace = (A.charpoly.roots.map fun l => l ^ 2).sum := by
  have h : (A * A).charpoly.roots = A.charpoly.roots.map fun l => l ^ 2 := by
    rw [charpoly_mul_self_eq_prod, ← roots_multiset_prod_X_sub_C (A.charpoly.roots.map (· ^ 2)),
      Multiset.map_map]
    rfl
  rw [trace_eq_sum_roots_charpoly, h]

end PhysicsMath.Mathematics
