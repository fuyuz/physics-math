module

public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Eigenvalues of `B A` and `A B`

For linear maps `A : V → W` and `B : W → V`, the maps `B ∘ A` and `A ∘ B` have the same
eigenvalues different from zero. Pure mathematics; no physical assumption is used.

## Main results
- `hasEigenvalue_comp_comm`
-/

@[expose] public section

open Module.End

namespace PhysicsMath.Mathematics

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

private theorem hasEigenvalue_comp_of_swap (A : V →ₗ[K] W) (B : W →ₗ[K] V) {μ : K} (hμ : μ ≠ 0)
    (h : HasEigenvalue (B ∘ₗ A) μ) : HasEigenvalue (A ∘ₗ B) μ := by
  obtain ⟨v, hv, hv0⟩ := h.exists_hasEigenvector
  rw [mem_eigenspace_iff, LinearMap.comp_apply] at hv
  refine hasEigenvalue_of_hasEigenvector (x := A v) ⟨mem_eigenspace_iff.2 ?_, fun h0 => ?_⟩
  · rw [LinearMap.comp_apply, hv, map_smul]
  · rw [h0, map_zero] at hv
    exact smul_ne_zero hμ hv0 hv.symm

/-- **`B ∘ A` and `A ∘ B` have the same nonzero eigenvalues.** -/
theorem hasEigenvalue_comp_comm (A : V →ₗ[K] W) (B : W →ₗ[K] V) {μ : K} (hμ : μ ≠ 0) :
    HasEigenvalue (B ∘ₗ A) μ ↔ HasEigenvalue (A ∘ₗ B) μ :=
  ⟨hasEigenvalue_comp_of_swap A B hμ, hasEigenvalue_comp_of_swap B A hμ⟩

end PhysicsMath.Mathematics
