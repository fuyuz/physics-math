module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.LinearCombination
public import PhysicsMath.Electromagnetism.GaugeSymmetry.GaugeTransformation

/-!
# The two quadratic invariants of the field strength

## Main results
- `fieldStrength_lorentz`: `F` transforms as a tensor
- `scalarInvariant_lorentz`: `F_μν F^μν` is invariant under all Lorentz matrices
- `pseudoscalarInvariant_lorentz`: `ε^μνρσ F_μν F_ρσ` is multiplied by `det Λ`

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §25
-/

@[expose] public section

open scoped Matrix

namespace PhysicsMath.Electromagnetism.GaugeSymmetry

open PhysicsMath.SpaceTime.Minkowski

/-- The field strength of the transformed derivatives is the transformed field strength. -/
theorem fieldStrength_lorentz (Λ d : Matrix (Fin 4) (Fin 4) ℝ) :
    fieldStrength (Λᵀ * d * Λ) = Λᵀ * fieldStrength d * Λ := by
  simp only [fieldStrength, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_assoc]

/-- The field strength is antisymmetric. -/
theorem fieldStrength_transpose (d : Matrix (Fin 4) (Fin 4) ℝ) :
    (fieldStrength d)ᵀ = -fieldStrength d := by
  simp [fieldStrength]

/-- A Lorentz matrix also preserves the inverse metric: `Λ η Λᵀ = η`. -/
theorem IsLorentz.mul_minkowskiMatrix_mul_transpose {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (h : IsLorentz Λ) : Λ * minkowskiMatrix * Λᵀ = minkowskiMatrix := by
  set η := minkowskiMatrix with hη
  have hsq : η * η = 1 := minkowskiMatrix_mul_self
  have h1 : (η * Λᵀ * η) * Λ = 1 := by
    rw [Matrix.mul_assoc η, Matrix.mul_assoc η, hη, h, ← hη, hsq]
  have h2 : Λ * (η * Λᵀ * η) = 1 := mul_eq_one_comm.mp h1
  calc Λ * η * Λᵀ = Λ * η * Λᵀ * (η * η) := by rw [hsq, Matrix.mul_one]
    _ = Λ * (η * Λᵀ * η) * η := by simp only [Matrix.mul_assoc]
    _ = η := by rw [h2, Matrix.one_mul]

/-- `F_μν F^μν = tr (η F η Fᵀ)`. -/
theorem scalarInvariant_eq_trace (F : Matrix (Fin 4) (Fin 4) ℝ) :
    scalarInvariant F = (minkowskiMatrix * F * minkowskiMatrix * Fᵀ).trace := by
  unfold scalarInvariant minkowskiMatrix Matrix.trace
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
  ring

/-- `F_μν F^μν` is a Lorentz scalar. -/
theorem scalarInvariant_lorentz {Λ : Matrix (Fin 4) (Fin 4) ℝ} (h : IsLorentz Λ)
    (F : Matrix (Fin 4) (Fin 4) ℝ) : scalarInvariant (Λᵀ * F * Λ) = scalarInvariant F := by
  have hΛ := h.mul_minkowskiMatrix_mul_transpose
  set η := minkowskiMatrix with hη
  have e : η * (Λᵀ * F * Λ) * η * (Λᵀ * F * Λ)ᵀ = (η * Λᵀ * F * η * Fᵀ) * Λ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
    calc _ = η * Λᵀ * F * (Λ * η * Λᵀ) * Fᵀ * Λ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hΛ]
  have e' : Λ * (η * Λᵀ * F * η * Fᵀ) = η * F * η * Fᵀ := by
    calc _ = (Λ * η * Λᵀ) * F * η * Fᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hΛ]
  rw [scalarInvariant_eq_trace, scalarInvariant_eq_trace, e, Matrix.trace_mul_comm, e']

/-- The sum over the 24 permutations in `pseudoscalarInvariant`, written out for an antisymmetric
matrix: it is eight times the Pfaffian. -/
theorem pseudoscalarInvariant_of_antisymm {F : Matrix (Fin 4) (Fin 4) ℝ} (hF : Fᵀ = -F) :
    pseudoscalarInvariant F = 8 * (F 0 1 * F 2 3 - F 0 2 * F 1 3 + F 0 3 * F 1 2) := by
  have h : ∀ μ ν, F ν μ = -F μ ν := fun μ ν => by
    have := congr_fun (congr_fun hF μ) ν
    simpa using this
  have hd : ∀ μ, F μ μ = 0 := fun μ => by linarith [h μ μ]
  have hp : pseudoscalarInvariant F = ∑ p : Equiv.Perm (Fin 4), ((Equiv.Perm.sign p : ℤ) : ℝ)
      * F (p 0) (p (Fin.succ 0)) * F (p (Fin.succ (Fin.succ 0)))
        (p (Fin.succ (Fin.succ (Fin.succ 0)))) := rfl
  rw [hp, ← Equiv.Perm.decomposeFin.symm.sum_comp]
  simp only [Fintype.sum_prod_type, Equiv.Perm.decomposeFin.symm_sign,
    Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ]
  simp only [← Equiv.Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type,
    Equiv.Perm.decomposeFin.symm_sign, Equiv.Perm.decomposeFin_symm_apply_zero,
    Equiv.Perm.decomposeFin_symm_apply_succ]
  simp [Fin.sum_univ_succ, Equiv.swap_apply_def, -Fin.succ_zero_eq_one, -Fin.succ_one_eq_two,
    Fin.succ_ne_zero]
  rw [h 0 1, h 0 2, h 0 3, h 1 2, h 1 3, h 2 3]
  ring

/-- `ε^μνρσ F_μν F_ρσ` is a pseudoscalar: a linear change of coordinates multiplies it by the
determinant. -/
theorem pseudoscalarInvariant_lorentz (Λ : Matrix (Fin 4) (Fin 4) ℝ)
    {F : Matrix (Fin 4) (Fin 4) ℝ} (hF : Fᵀ = -F) :
    pseudoscalarInvariant (Λᵀ * F * Λ) = Λ.det * pseudoscalarInvariant F := by
  have hF' : (Λᵀ * F * Λ)ᵀ = -(Λᵀ * F * Λ) := by
    simp [Matrix.transpose_mul, hF, Matrix.mul_assoc]
  have h : ∀ μ ν, F ν μ = -F μ ν := fun μ ν => by
    have := congr_fun (congr_fun hF μ) ν
    simpa using this
  have hd : ∀ μ, F μ μ = 0 := fun μ => by linarith [h μ μ]
  rw [pseudoscalarInvariant_of_antisymm hF, pseudoscalarInvariant_of_antisymm hF']
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, hd, h 0 1, h 0 2, h 0 3,
    h 1 2, h 1 3, h 2 3]
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  ring

end PhysicsMath.Electromagnetism.GaugeSymmetry
