module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
# Bounded self-adjoint perturbations of self-adjoint operators

For a self-adjoint operator `A` and a bounded self-adjoint operator `B`, the operator `B + A` on
the domain of `A` is self-adjoint. No physical content.

## Main results
- `isSelfAdjoint_vadd`

## References
- T. Kato, *Perturbation Theory for Linear Operators*, V.4
-/

@[expose] public section

open scoped InnerProductSpace
open LinearPMap

namespace PhysicsMath.Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **A bounded self-adjoint perturbation** of a self-adjoint operator is self-adjoint. -/
theorem isSelfAdjoint_vadd {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {B : H →L[ℂ] H}
    (hB : IsSelfAdjoint B) : IsSelfAdjoint ((B : H →ₗ[ℂ] H) +ᵥ A) := by
  have hBs : ∀ x y, ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ := hB.isSymmetric
  have hd : Dense (((B : H →ₗ[ℂ] H) +ᵥ A).domain : Set H) := hA.dense_domain
  have hAs : A.IsFormalAdjoint A := by
    have h := adjoint_isFormalAdjoint (T := A) hA.dense_domain
    rwa [isSelfAdjoint_def.mp hA] at h
  have hsymm : ((B : H →ₗ[ℂ] H) +ᵥ A).IsFormalAdjoint ((B : H →ₗ[ℂ] H) +ᵥ A) := by
    intro x y
    rw [LinearPMap.vadd_apply, LinearPMap.vadd_apply, inner_add_left, inner_add_right,
      ContinuousLinearMap.coe_coe,       hBs, hAs x y]
  have hle := hsymm.le_adjoint hd
  have hdom : ((B : H →ₗ[ℂ] H) +ᵥ A).adjoint.domain ≤ ((B : H →ₗ[ℂ] H) +ᵥ A).domain := by
    intro y hy
    set w := ((B : H →ₗ[ℂ] H) +ᵥ A).adjoint ⟨y, hy⟩
    have h : y ∈ A.adjoint.domain := by
      refine mem_adjoint_domain_of_exists y ⟨w - B y, fun x => ?_⟩
      have h := adjoint_isFormalAdjoint hd ⟨y, hy⟩ x
      rw [LinearPMap.vadd_apply, inner_add_right, ContinuousLinearMap.coe_coe, ← hBs] at h
      rw [inner_sub_left, sub_eq_iff_eq_add']
      exact h
    rwa [isSelfAdjoint_def.mp hA] at h
  rw [isSelfAdjoint_def]
  exact (eq_of_le_of_domain_eq hle (le_antisymm hle.1 hdom)).symm

end PhysicsMath.Mathematics
