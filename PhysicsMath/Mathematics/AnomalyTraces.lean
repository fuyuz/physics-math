module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Traces of cubes of matrices

The traces that appear when the trace of the cube of a representation is computed: polarization of
`tr M³`, block diagonal sums, shifts by a multiple of the identity, sums `A ⊗ 1 + 1 ⊗ B`, the
contragredient `-Aᵀ`, and traceless `2 × 2` matrices. Pure mathematics; no physical assumption is
used.

## Main results
- `trace_cube_polarization`: the alternating sum of `tr (·)³` is `3 tr (a (b c + c b))`
- `trace_blockSum_pow`: traces of powers of a block diagonal representation
- `trace_add_smul_one_pow_three`, `trace_kronecker_sum_pow_three`
- `trace_pow_three_eq_zero_of_trace_eq_zero`: traceless `2 × 2` matrices
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix
open scoped Kronecker

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {R : Type*} [CommRing R]

/-- **Polarization** of the cubic form `M ↦ tr M³`: its third difference is the symmetrized
trace. -/
theorem trace_cube_polarization (a b c : Matrix m m R) :
    trace ((a + b + c) ^ 3) - trace ((a + b) ^ 3) - trace ((a + c) ^ 3) - trace ((b + c) ^ 3)
        + trace (a ^ 3) + trace (b ^ 3) + trace (c ^ 3)
      = 3 * trace (a * (b * c + c * b)) := by
  have cycle : ∀ x y z : Matrix m m R, trace (x * (y * z)) = trace (y * (z * x)) := by
    intro x y z
    rw [trace_mul_comm, Matrix.mul_assoc]
  simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.add_mul, Matrix.mul_add, trace_add,
    Matrix.mul_assoc]
  rw [cycle b c a, cycle c b a, cycle b a c, cycle c a b]
  ring

/-- `tr (M + c)³ = tr M³ + 3 c tr M² + 3 c² tr M + c³ d` in dimension `d`. -/
theorem trace_add_smul_one_pow_three (M : Matrix m m R) (c : R) :
    trace ((M + c • 1) ^ 3)
      = trace (M ^ 3) + 3 * c * trace (M ^ 2) + 3 * c ^ 2 * trace M
        + c ^ 3 * Fintype.card m := by
  simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_one, smul_add, smul_smul, trace_add, trace_smul, trace_one,
    smul_eq_mul]
  ring

/-- The cube of the contragredient `-Aᵀ` has the opposite trace. -/
theorem trace_neg_transpose_pow_three (A : Matrix m m R) :
    trace ((-Aᵀ) ^ 3) = -trace (A ^ 3) := by
  rw [Odd.neg_pow (by decide : Odd 3), ← transpose_pow, trace_neg, trace_transpose]

/-- The square of the contragredient `-Aᵀ` has the same trace. -/
theorem trace_neg_transpose_pow_two (A : Matrix m m R) : trace ((-Aᵀ) ^ 2) = trace (A ^ 2) := by
  rw [neg_sq, ← transpose_pow, trace_transpose]

/-- `tr (A ⊗ 1 + 1 ⊗ B)`. -/
theorem trace_kronecker_sum (A : Matrix m m R) (B : Matrix n n R) :
    trace (A ⊗ₖ (1 : Matrix n n R) + (1 : Matrix m m R) ⊗ₖ B)
      = trace A * Fintype.card n + Fintype.card m * trace B := by
  rw [trace_add, trace_kronecker, trace_kronecker, trace_one, trace_one]

/-- `tr (A ⊗ 1 + 1 ⊗ B)²`. -/
theorem trace_kronecker_sum_pow_two (A : Matrix m m R) (B : Matrix n n R) :
    trace ((A ⊗ₖ (1 : Matrix n n R) + (1 : Matrix m m R) ⊗ₖ B) ^ 2)
      = trace (A ^ 2) * Fintype.card n + 2 * trace A * trace B
        + Fintype.card m * trace (B ^ 2) := by
  simp only [pow_two, Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, trace_add, trace_kronecker, trace_one]
  ring

/-- `tr (A ⊗ 1 + 1 ⊗ B)³`. -/
theorem trace_kronecker_sum_pow_three (A : Matrix m m R) (B : Matrix n n R) :
    trace ((A ⊗ₖ (1 : Matrix n n R) + (1 : Matrix m m R) ⊗ₖ B) ^ 3)
      = trace (A ^ 3) * Fintype.card n + 3 * trace (A ^ 2) * trace B
        + 3 * trace A * trace (B ^ 2) + Fintype.card m * trace (B ^ 3) := by
  simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.add_mul, Matrix.mul_add,
    ← mul_kronecker_mul, Matrix.mul_one, trace_add, trace_kronecker, trace_one]
  ring

/-- A traceless `2 × 2` matrix has a traceless cube. -/
theorem trace_pow_three_eq_zero_of_trace_eq_zero {B : Matrix (Fin 2) (Fin 2) R}
    (h : trace B = 0) : trace (B ^ 3) = 0 := by
  have h11 : B 1 1 = -B 0 0 := by
    rw [trace_fin_two] at h
    exact eq_neg_of_add_eq_zero_right h
  simp only [pow_succ, pow_zero, Matrix.one_mul, trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, h11]
  ring

section BlockSum

variable {S V : Type*} [Semiring S] [AddCommMonoid V] [Module S V] [Module S R]

/-- The block diagonal sum of two linear families of matrices: the direct sum of two
representations. -/
def blockSum (f : V →ₗ[S] Matrix m m R) (g : V →ₗ[S] Matrix n n R) :
    V →ₗ[S] Matrix (m ⊕ n) (m ⊕ n) R where
  toFun X := fromBlocks (f X) 0 0 (g X)
  map_add' X Y := by simp only [map_add, fromBlocks_add, add_zero]
  map_smul' c X := by simp only [map_smul, RingHom.id_apply, fromBlocks_smul, smul_zero]

variable (f : V →ₗ[S] Matrix m m R) (g : V →ₗ[S] Matrix n n R)

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem blockSum_apply (X : V) : blockSum f g X = fromBlocks (f X) 0 0 (g X) := rfl

theorem blockSum_pow (X : V) (k : ℕ) :
    blockSum f g X ^ k = fromBlocks (f X ^ k) 0 0 (g X ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, pow_zero, fromBlocks_one]
  | succ k ih =>
    rw [pow_succ, ih, blockSum_apply, fromBlocks_multiply, pow_succ, pow_succ]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

omit [DecidableEq m] [DecidableEq n] in
theorem trace_blockSum (X : V) : trace (blockSum f g X) = trace (f X) + trace (g X) := by
  rw [blockSum_apply, trace_fromBlocks]

theorem trace_blockSum_pow (X : V) (k : ℕ) :
    trace (blockSum f g X ^ k) = trace (f X ^ k) + trace (g X ^ k) := by
  rw [blockSum_pow, trace_fromBlocks]

end BlockSum

end PhysicsMath.Mathematics
