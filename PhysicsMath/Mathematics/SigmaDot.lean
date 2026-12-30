module

public import PhysicsMath.Mathematics.SpinorHarmonics

/-!
# The matrices `σ·y`

Algebra of `σ·y` for real vectors `y ∈ ℝ³`, in addition to `SpinorHarmonics.lean`. Pure
mathematics; no physical assumption is used.

## Main results
- `conjTranspose_sigmaDot`: `σ·y` is Hermitian
- `sigmaDot_mul_self`: `(σ·y)² = |y|²`
- `sigmaDot_mul_sub`: `[σ·v, σᵢ] = 2i (σ × v)ᵢ`
- `sum_smul_cross`: `a · i (σ × q) = σ · (i q × a)` for complex `a`, `q`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix Complex

theorem conjTranspose_sigmaDot (y : Fin 3 → ℝ) : (sigmaDot y)ᴴ = sigmaDot y := by
  simp only [sigmaDot, conjTranspose_sum, conjTranspose_smul, conjTranspose_pauliSigma,
    Complex.star_def, conj_ofReal]

/-- `(σ · y)² = |y|²`, as matrices. -/
theorem sigmaDot_mul_self (y : Fin 3 → ℝ) :
    sigmaDot y * sigmaDot y = (radiusSq y : ℂ) • 1 := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [← mulVec_mulVec, sigmaDot_mulVec_sigmaDot, smul_mulVec, one_mulVec]

/-- `[σ · v, σᵢ] = 2i (σ × v)ᵢ`, with the indices taken cyclically. -/
theorem sigmaDot_mul_sub (v : Fin 3 → ℝ) (i : Fin 3) :
    sigmaDot v * pauliSigma i - pauliSigma i * sigmaDot v
      = (2 * I) • ((v (i + 2) : ℂ) • pauliSigma (i + 1)
        - (v (i + 1) : ℂ) • pauliSigma (i + 2)) := by
  have h10 : (1 + 2 : Fin 3) = 0 := by decide
  have h11 : (1 + 1 : Fin 3) = 2 := by decide
  have h20 : (2 + 1 : Fin 3) = 0 := by decide
  have h21 : (2 + 2 : Fin 3) = 1 := by decide
  fin_cases i <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, zero_add, h10, h11, h20, h21,
      sigmaDot, Fin.sum_univ_three, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
      pauliSigma_mul_self, pauliSigma_zero_mul_one, pauliSigma_one_mul_zero,
      pauliSigma_one_mul_two, pauliSigma_two_mul_one, pauliSigma_two_mul_zero,
      pauliSigma_zero_mul_two]
    module

/-- **The magnetic field in the coupling**: `𝐚 · i (σ × 𝐪) = σ · (i 𝐪 × 𝐚)`, for a complex
amplitude `𝐚`. -/
theorem sum_smul_cross (a q : Fin 3 → ℂ) :
    ∑ i, a i • (I • (q (i + 2) • pauliSigma (i + 1) - q (i + 1) • pauliSigma (i + 2)))
      = ∑ j, (I * (q (j + 1) * a (j + 2) - q (j + 2) * a (j + 1))) • pauliSigma j := by
  have h10 : (1 + 2 : Fin 3) = 0 := by decide
  have h11 : (1 + 1 : Fin 3) = 2 := by decide
  have h20 : (2 + 1 : Fin 3) = 0 := by decide
  have h21 : (2 + 2 : Fin 3) = 1 := by decide
  simp only [Fin.sum_univ_three, zero_add, h10, h11, h20, h21]
  module

end PhysicsMath.Mathematics
