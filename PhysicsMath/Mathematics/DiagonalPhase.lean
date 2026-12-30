module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Diagonal unitary operators with phases

Multiplication of the coordinates of `ℂⁿ` by numbers of modulus one. Pure mathematics; no physical
assumption is used.

## Main definitions
- `diagonalPhase θ`: `f_j ↦ e^{i θ_j} f_j`

## Main results
- `inner_diagonalPhase`: `⟪f, e^{iθ} f⟫ = ∑ |f_j|² e^{i θ_j}`
- `diagonalPhase_add`
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.Mathematics

variable {κ : Type*} [Fintype κ]

/-- The unitary operator `f_j ↦ e^{i θ_j} f_j` of `ℂ^κ`. -/
noncomputable def diagonalPhase (θ : κ → ℝ) : EuclideanSpace ℂ κ ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ where
  toFun f := WithLp.toLp 2 fun j => Complex.exp (θ j * Complex.I) * f j
  invFun f := WithLp.toLp 2 fun j => Complex.exp (-θ j * Complex.I) * f j
  map_add' f g := by
    ext j
    simp [mul_add]
  map_smul' c f := by
    ext j
    simp [mul_left_comm]
  left_inv f := by
    ext j
    simp [← mul_assoc, ← Complex.exp_add]
  right_inv f := by
    ext j
    simp [← mul_assoc, ← Complex.exp_add]
  norm_map' f := by
    simp [EuclideanSpace.norm_eq]

@[simp]
theorem diagonalPhase_apply (θ : κ → ℝ) (f : EuclideanSpace ℂ κ) (j : κ) :
    diagonalPhase θ f j = Complex.exp (θ j * Complex.I) * f j := rfl

theorem inner_diagonalPhase (θ : κ → ℝ) (f g : EuclideanSpace ℂ κ) :
    ⟪f, diagonalPhase θ g⟫_ℂ = ∑ j, conj (f j) * g j * Complex.exp (θ j * Complex.I) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.inner_apply, diagonalPhase_apply]
  ring

theorem diagonalPhase_add (θ φ : κ → ℝ) (f : EuclideanSpace ℂ κ) :
    diagonalPhase (θ + φ) f = diagonalPhase θ (diagonalPhase φ f) := by
  ext j
  simp [add_mul, Complex.exp_add, mul_assoc]

@[simp]
theorem diagonalPhase_zero (f : EuclideanSpace ℂ κ) : diagonalPhase 0 f = f := by
  ext j
  simp

end PhysicsMath.Mathematics
