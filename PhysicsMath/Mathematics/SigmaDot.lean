module

public import PhysicsMath.Mathematics.PauliMatrices
public import PhysicsMath.Mathematics.Radius

/-!
# The matrices `σ·y`

Algebra of `σ·y` for real vectors `y ∈ ℝ³`. Pure mathematics; no physical assumption is used.

## Main definitions
- `sigmaDot y`: the matrix `σ·y = y₁σ_x + y₂σ_y + y₃σ_z`

## Main results
- `sigmaDot_eq_of`: the matrix written out
- `sigmaDot_add`, `sigmaDot_neg`, `sigmaDot_smul`: linearity in `y`
- `conjTranspose_sigmaDot`, `isHermitian_sigmaDot`: `σ·y` is Hermitian
- `sigmaDot_mul_self`: `(σ·y)² = |y|²`
- `sum_normSq_sigmaDot_mulVec`: `|(σ·y) v|² = |y|² |v|²`
- `sigmaDot_mul_sub`: `[σ·v, σᵢ] = 2i (σ × v)ᵢ`
- `sum_smul_cross`: `a · i (σ × q) = σ · (i q × a)` for complex `a`, `q`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix Complex

/-- The matrix `σ·y`. -/
noncomputable def sigmaDot (y : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ i, (y i : ℂ) • pauliSigma i

/-- The matrix `σ·y` written out. -/
theorem sigmaDot_eq_of (y : Fin 3 → ℝ) :
    sigmaDot y = !![(y 2 : ℂ), y 0 - I * y 1; y 0 + I * y 1, -(y 2 : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigmaDot, pauliSigma, Fin.sum_univ_three, mul_comm I, sub_eq_add_neg]

theorem sigmaDot_add (y z : Fin 3 → ℝ) : sigmaDot (y + z) = sigmaDot y + sigmaDot z := by
  simp only [sigmaDot, Pi.add_apply, ofReal_add, add_smul, Finset.sum_add_distrib]

theorem sigmaDot_neg (y : Fin 3 → ℝ) : sigmaDot (-y) = -sigmaDot y := by
  simp only [sigmaDot, Pi.neg_apply, ofReal_neg, neg_smul, Finset.sum_neg_distrib]

theorem sigmaDot_smul (c : ℝ) (y : Fin 3 → ℝ) : sigmaDot (c • y) = (c : ℂ) • sigmaDot y := by
  simp only [sigmaDot, Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul, ofReal_mul]

theorem sigmaDot_mulVec (y : Fin 3 → ℝ) (v : Fin 2 → ℂ) :
    sigmaDot y *ᵥ v = ![(y 0 : ℂ) * v 1 - I * ((y 1 : ℂ) * v 1) + (y 2 : ℂ) * v 0,
      (y 0 : ℂ) * v 0 + I * ((y 1 : ℂ) * v 0) - (y 2 : ℂ) * v 1] := by
  funext a
  fin_cases a <;>
    simp [sigmaDot, pauliSigma, Matrix.mulVec, dotProduct, Matrix.sum_apply,
      Fin.sum_univ_three, Fin.sum_univ_two] <;> ring

/-- `(σ·y)² = |y|²`. -/
theorem sigmaDot_mulVec_sigmaDot (y : Fin 3 → ℝ) (v : Fin 2 → ℂ) :
    sigmaDot y *ᵥ (sigmaDot y *ᵥ v) = (radiusSq y : ℂ) • v := by
  rw [sigmaDot_mulVec, sigmaDot_mulVec, radiusSq, Fin.sum_univ_three]
  funext a
  fin_cases a <;> simp <;> ring_nf <;> simp only [I_sq] <;> ring

/-- `(σ · y)² = |y|²`, as matrices. -/
theorem sigmaDot_mul_self (y : Fin 3 → ℝ) :
    sigmaDot y * sigmaDot y = (radiusSq y : ℂ) • 1 := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [← mulVec_mulVec, sigmaDot_mulVec_sigmaDot, smul_mulVec, one_mulVec]

/-- `|(σ·y) v|² = |y|² |v|²`. -/
theorem sum_normSq_sigmaDot_mulVec (y : Fin 3 → ℝ) (v : Fin 2 → ℂ) :
    ∑ a, normSq ((sigmaDot y *ᵥ v) a) = radiusSq y * ∑ a, normSq (v a) := by
  rw [sigmaDot_mulVec, radiusSq, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [cons_val_zero, cons_val_one, cons_val_fin_one, normSq_apply, add_re, add_im,
    sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, zero_mul, one_mul,
    sub_zero, add_zero, zero_sub, zero_add]
  ring

theorem conjTranspose_sigmaDot (y : Fin 3 → ℝ) : (sigmaDot y)ᴴ = sigmaDot y := by
  simp only [sigmaDot, conjTranspose_sum, conjTranspose_smul, conjTranspose_pauliSigma,
    Complex.star_def, conj_ofReal]

theorem isHermitian_sigmaDot (y : Fin 3 → ℝ) : (sigmaDot y).IsHermitian :=
  conjTranspose_sigmaDot y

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
