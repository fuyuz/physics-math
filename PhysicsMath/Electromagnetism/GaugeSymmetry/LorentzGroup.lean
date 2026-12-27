module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import PhysicsMath.Electromagnetism.GaugeSymmetry.Basic
public import PhysicsMath.SpaceTime.Minkowski.Lorentz

/-!
# Lorentz matrices and the Lorentz group

The matrices with `Λᵀ η Λ = η`, used for the pointwise Lorentz symmetry, are exactly the matrices
of the elements of `lorentzGroup`. Pure mathematics; nothing is assumed about nature.

## Main results
- `isLorentz_iff_exists_lorentzGroup`: `IsLorentz Λ` ↔ `Λ` is the matrix of a Lorentz
  transformation

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §4, §6
-/

@[expose] public section

open scoped Matrix

namespace PhysicsMath.Electromagnetism.GaugeSymmetry

open PhysicsMath.SpaceTime.Minkowski

/-- `u · v = uᵀ η v`. -/
theorem minkowski_eq_dotProduct (u v : FourVector) : minkowski u v = u ⬝ᵥ (eta *ᵥ v) := by
  simp only [minkowski_eq_sum, dotProduct, eta, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- `(Λ u) · (Λ v) = uᵀ (Λᵀ η Λ) v`. -/
theorem minkowski_mulVec (Λ : Matrix (Fin 4) (Fin 4) ℝ) (u v : FourVector) :
    minkowski (Λ *ᵥ u) (Λ *ᵥ v) = u ⬝ᵥ ((Λᵀ * eta * Λ) *ᵥ v) := by
  rw [minkowski_eq_dotProduct, ← Matrix.vecMul_transpose Λ u, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- A matrix satisfies `Λᵀ η Λ = η` if and only if it preserves the Minkowski inner product. -/
theorem isLorentz_iff_minkowski (Λ : Matrix (Fin 4) (Fin 4) ℝ) :
    IsLorentz Λ ↔ ∀ u v, minkowski (Λ *ᵥ u) (Λ *ᵥ v) = minkowski u v := by
  constructor
  · intro h u v
    rw [minkowski_mulVec, h, minkowski_eq_dotProduct]
  · intro h
    ext μ ν
    have := h (Pi.single μ 1) (Pi.single ν 1)
    rw [minkowski_mulVec, minkowski_eq_dotProduct] at this
    simpa only [Matrix.mulVec_single_one, single_one_dotProduct, Matrix.col_apply] using this

/-- **The Lorentz matrices are the matrices of the Lorentz group**: `Λᵀ η Λ = η` holds if and only
if `Λ` is the matrix, in the standard basis, of an element of `lorentzGroup`. -/
theorem isLorentz_iff_exists_lorentzGroup (Λ : Matrix (Fin 4) (Fin 4) ℝ) :
    IsLorentz Λ ↔ ∃ L : lorentzGroup, LinearMap.toMatrix' L.1.toLinearMap = Λ := by
  rw [isLorentz_iff_minkowski]
  constructor
  · intro h
    refine ⟨lorentzGroup.ofLinearMap (Matrix.toLin' Λ) h, ?_⟩
    exact Matrix.toMatrix'_mulVecLin Λ
  · rintro ⟨L, rfl⟩ u v
    simp only [LinearMap.toMatrix'_mulVec]
    exact L.2 u v

end PhysicsMath.Electromagnetism.GaugeSymmetry
