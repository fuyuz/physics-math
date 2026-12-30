module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Tangent directions of a family of projections

For an orthogonal projection `P` the derivative `D` of a family of projections through `P` is
Hermitian with `P D P = 0`, so it is `X + X†` with `X = D P`, which maps the range of `P` to its
orthogonal complement. Traces of products of two derivatives are the real and imaginary parts of
the Frobenius inner product of the two `X`. No physical assumption is used.

## Main definitions
- `frobeniusVec X`: the matrix `X` as a vector, with `⟪X, Y⟫ = tr (X† Y)`

## Main results
- `mul_mul_eq_zero_of_eq_add`: `P D P = 0` from the product rule for `P² = P`
- `trace_mul_offDiagonal`, `trace_mul_commutator_offDiagonal`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix
open scoped InnerProductSpace ComplexConjugate

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The matrix `X` as a vector of `ℂ^(m × n)`. -/
noncomputable def frobeniusVec (X : Matrix m n ℂ) : EuclideanSpace ℂ (m × n) :=
  WithLp.toLp 2 fun p => X p.1 p.2

theorem inner_frobeniusVec (X Y : Matrix m n ℂ) :
    ⟪frobeniusVec X, frobeniusVec Y⟫_ℂ = (Xᴴ * Y).trace := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type_right]
  simp only [frobeniusVec, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    conjTranspose_apply, RCLike.inner_apply, ← starRingEnd_apply, mul_comm]

omit [Fintype m] [Fintype n] in
theorem frobeniusVec_add (X Y : Matrix m n ℂ) :
    frobeniusVec (X + Y) = frobeniusVec X + frobeniusVec Y := rfl

omit [Fintype m] [Fintype n] in
theorem frobeniusVec_smul (c : ℂ) (X : Matrix m n ℂ) :
    frobeniusVec (c • X) = c • frobeniusVec X := rfl

omit [Fintype m] [Fintype n] in
theorem frobeniusVec_eq_zero_iff (X : Matrix m n ℂ) : frobeniusVec X = 0 ↔ X = 0 := by
  constructor
  · intro h
    ext i j
    exact congrFun (congrArg WithLp.ofLp h) (i, j)
  · rintro rfl
    rfl

variable {P D E : Matrix n n ℂ}

/-- The derivative `D` of an idempotent family at `P`, which by the product rule satisfies
`D = D P + P D`, has `P D P = 0`. -/
theorem mul_mul_eq_zero_of_eq_add (hP : P * P = P) (h : D = D * P + P * D) : P * D * P = 0 := by
  have e : P * D * P = P * D * P + P * D * P := by
    conv_lhs => rw [h]
    rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc P D P, Matrix.mul_assoc (P * D), hP,
      ← Matrix.mul_assoc P P D, hP]
  exact add_eq_left.1 e.symm

private theorem trace_offDiagonal (hP : P * P = P) (hPh : P.IsHermitian) (hD : D.IsHermitian) :
    ((D * P)ᴴ * (E * P)).trace = (P * D * E).trace := by
  rw [conjTranspose_mul, hD.eq, hPh.eq, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hP]

private theorem trace_offDiagonal' (hP : P * P = P) (hPh : P.IsHermitian) (hE : E.IsHermitian) :
    ((E * P)ᴴ * (D * P)).trace = (D * P * E).trace := by
  rw [trace_offDiagonal hP hPh hE, trace_mul_cycle]

/-- `tr (D E) = ⟨DP, EP⟩ + ⟨EP, DP⟩`. -/
theorem trace_mul_offDiagonal (hP : P * P = P) (hPh : P.IsHermitian) (hD : D.IsHermitian)
    (hE : E.IsHermitian) (hDP : D = D * P + P * D) :
    (D * E).trace = ((D * P)ᴴ * (E * P)).trace + ((E * P)ᴴ * (D * P)).trace := by
  rw [trace_offDiagonal hP hPh hD, trace_offDiagonal' hP hPh hE, ← trace_add,
    ← Matrix.add_mul, add_comm (P * D), ← hDP]

/-- `tr (P [D, E]) = ⟨DP, EP⟩ - ⟨EP, DP⟩`. -/
theorem trace_mul_commutator_offDiagonal (hP : P * P = P) (hPh : P.IsHermitian)
    (hD : D.IsHermitian) (hE : E.IsHermitian) :
    (P * (D * E - E * D)).trace
      = ((D * P)ᴴ * (E * P)).trace - ((E * P)ᴴ * (D * P)).trace := by
  rw [trace_offDiagonal hP hPh hD, trace_offDiagonal hP hPh hE, Matrix.mul_sub, trace_sub,
    Matrix.mul_assoc, Matrix.mul_assoc]

variable [DecidableEq n]

/-- `(1 - P) D P = D P`, as `P D P = 0`. -/
theorem one_sub_mul_mul (hP : P * P = P) (hDP : D = D * P + P * D) :
    (1 - P) * D * P = D * P := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, mul_mul_eq_zero_of_eq_add hP hDP,
    sub_zero]

end PhysicsMath.Mathematics
