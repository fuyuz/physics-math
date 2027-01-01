module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Partial traces of matrices

A matrix over a product `m × n` of index sets has two partial traces: over the first and over the
second factor. They are determined by the traces against matrices of one factor. No physical
assumption is used.

## Main definitions
- `traceFst X`, `traceSnd X`: the partial traces over the first and the second index

## Main results
- `trace_traceSnd_mul`, `trace_traceFst_mul`: `tr (tr₂ X · a) = tr (X (a ⊗ 1))` and its mirror image
- `traceSnd_kronecker`, `traceFst_kronecker`: the partial traces of `a ⊗ b`
-/

@[expose] public section

open Matrix Finset
open scoped Kronecker

namespace PhysicsMath.Mathematics

variable {m n R : Type*} [Fintype m] [Fintype n]

section Semiring

variable [CommSemiring R]

/-- The partial trace over the first factor. -/
def traceFst (X : Matrix (m × n) (m × n) R) : Matrix n n R :=
  Matrix.of fun j j' => ∑ i, X (i, j) (i, j')

/-- The partial trace over the second factor. -/
def traceSnd (X : Matrix (m × n) (m × n) R) : Matrix m m R :=
  Matrix.of fun i i' => ∑ j, X (i, j) (i', j)

omit [Fintype n] in
theorem traceFst_apply (X : Matrix (m × n) (m × n) R) (j j' : n) :
    traceFst X j j' = ∑ i, X (i, j) (i, j') := rfl

omit [Fintype m] in
theorem traceSnd_apply (X : Matrix (m × n) (m × n) R) (i i' : m) :
    traceSnd X i i' = ∑ j, X (i, j) (i', j) := rfl

omit [Fintype n] in
theorem traceFst_add (X Y : Matrix (m × n) (m × n) R) :
    traceFst (X + Y) = traceFst X + traceFst Y := by
  ext i j
  simp only [traceFst_apply, Matrix.add_apply, sum_add_distrib]

omit [Fintype n] in
theorem traceFst_smul (c : R) (X : Matrix (m × n) (m × n) R) :
    traceFst (c • X) = c • traceFst X := by
  ext i j
  simp only [traceFst_apply, Matrix.smul_apply, smul_eq_mul, mul_sum]

omit [Fintype m] in
theorem traceSnd_add (X Y : Matrix (m × n) (m × n) R) :
    traceSnd (X + Y) = traceSnd X + traceSnd Y := by
  ext i j
  simp only [traceSnd_apply, Matrix.add_apply, sum_add_distrib]

omit [Fintype m] in
theorem traceSnd_smul (c : R) (X : Matrix (m × n) (m × n) R) :
    traceSnd (c • X) = c • traceSnd X := by
  ext i j
  simp only [traceSnd_apply, Matrix.smul_apply, smul_eq_mul, mul_sum]

/-- `tr (tr₂ X) = tr X`. -/
theorem trace_traceSnd (X : Matrix (m × n) (m × n) R) : (traceSnd X).trace = X.trace := by
  simp only [Matrix.trace, diag_apply, traceSnd_apply, Fintype.sum_prod_type]

/-- `tr (tr₁ X) = tr X`. -/
theorem trace_traceFst (X : Matrix (m × n) (m × n) R) : (traceFst X).trace = X.trace := by
  simp only [Matrix.trace, diag_apply, traceFst_apply, Fintype.sum_prod_type_right]

/-- `tr (tr₂ X · a) = tr (X (a ⊗ 1))`. -/
theorem trace_traceSnd_mul [DecidableEq n] (X : Matrix (m × n) (m × n) R) (a : Matrix m m R) :
    (traceSnd X * a).trace = (X * (a ⊗ₖ (1 : Matrix n n R))).trace := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, traceSnd_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
    ite_true, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  exact sum_comm

/-- `tr (tr₁ X · b) = tr (X (1 ⊗ b))`. -/
theorem trace_traceFst_mul [DecidableEq m] (X : Matrix (m × n) (m × n) R) (b : Matrix n n R) :
    (traceFst X * b).trace = (X * ((1 : Matrix m m R) ⊗ₖ b)).trace := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, traceFst_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true, sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  exact sum_comm

omit [Fintype m] in
/-- `tr₂ (a ⊗ b) = (tr b) a`. -/
theorem traceSnd_kronecker (a : Matrix m m R) (b : Matrix n n R) :
    traceSnd (a ⊗ₖ b) = b.trace • a := by
  ext i i'
  simp only [traceSnd_apply, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace,
    diag_apply, ← mul_sum, mul_comm]

omit [Fintype n] in
/-- `tr₁ (a ⊗ b) = (tr a) b`. -/
theorem traceFst_kronecker (a : Matrix m m R) (b : Matrix n n R) :
    traceFst (a ⊗ₖ b) = a.trace • b := by
  ext j j'
  simp only [traceFst_apply, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace,
    diag_apply, ← sum_mul]

end Semiring

end PhysicsMath.Mathematics
