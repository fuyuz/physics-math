module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Exponentials of matrices

Two formulas for the exponential of a matrix: it commutes with passing to the operator on
`EuclideanSpace`, and for a matrix that is diagonalized by a unitary matrix it is computed from the
eigenvalues.

Pure mathematics; no physical assumption is used.

## Main results
- `exp_toEuclideanCLM`
- `exp_conj_diagonal`: `exp (-β U D U*) = U exp (-β D) U*`
- `trace_exp_conj_diagonal`, `trace_exp_neg_smul`: the trace of the exponential as a sum over
  the eigenvalues
-/

@[expose] public section

open Matrix

namespace PhysicsMath.Mathematics

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}

open scoped Matrix.Norms.L2Operator in
/-- The exponential of the operator of a matrix is the operator of its exponential. -/
theorem exp_toEuclideanCLM (M : Matrix ι ι ℂ) :
    NormedSpace.exp (toEuclideanCLM (𝕜 := ℂ) M)
      = toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp M) := by
  have : NormedAlgebra ℚ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact (NormedSpace.map_exp (toEuclideanCLM (𝕜 := ℂ) (n := ι))
    (LinearMap.continuous_of_finiteDimensional
      (toEuclideanCLM (𝕜 := ℂ) (n := ι)).toAlgEquiv.toLinearMap) M).symm

/-- `exp (-β U D U*) = U exp (-β D) U*`. -/
theorem exp_conj_diagonal (hU : U ∈ unitaryGroup ι ℂ) (d : ι → ℝ) (β : ℝ) :
    NormedSpace.exp ((-β : ℂ) • (U * diagonal (fun i => (d i : ℂ)) * star U))
      = U * diagonal (fun i => (Real.exp (-β * d i) : ℂ)) * star U := by
  have h := Unitary.mul_star_self_of_mem hU
  have h' := Unitary.star_mul_self_of_mem hU
  have hinv : U⁻¹ = star U := inv_eq_right_inv h
  have hu : IsUnit U := ⟨⟨U, star U, h, h'⟩, rfl⟩
  rw [← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul, ← hinv, exp_conj _ _ hu,
    exp_diagonal]
  congr 3
  funext i
  rw [Pi.coe_exp, Pi.smul_apply, smul_eq_mul, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  push_cast
  ring_nf

/-- `tr exp (-β U D U*) = ∑ exp (-β d i)`. -/
theorem trace_exp_conj_diagonal (hU : U ∈ unitaryGroup ι ℂ) (d : ι → ℝ) (β : ℝ) :
    (NormedSpace.exp ((-β : ℂ) • (U * diagonal (fun i => (d i : ℂ)) * star U))).trace
      = ((∑ i, Real.exp (-β * d i) : ℝ) : ℂ) := by
  rw [exp_conj_diagonal hU, trace_mul_cycle, Unitary.star_mul_self_of_mem hU, one_mul,
    trace_diagonal, Complex.ofReal_sum]

/-- The trace of `exp (-β H)` for a Hermitian matrix `H` is the sum over its eigenvalues. -/
theorem trace_exp_neg_smul {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (β : ℝ) :
    (NormedSpace.exp ((-β : ℂ) • H)).trace
      = ((∑ i, Real.exp (-β * hH.eigenvalues i) : ℝ) : ℂ) := by
  have h := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  conv_lhs => rw [h]
  exact trace_exp_conj_diagonal hH.eigenvectorUnitary.2 _ _

end PhysicsMath.Mathematics
