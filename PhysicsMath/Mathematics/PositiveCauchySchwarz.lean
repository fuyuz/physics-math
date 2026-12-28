module

public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# The Cauchy–Schwarz inequality for a positive operator

`|⟨a, T b⟩|² ≤ ⟨a, T a⟩ ⟨b, T b⟩` for a positive operator `T`. Pure mathematics; no physical
assumption is used.

## Main results
- `norm_inner_apply_sq_le`
-/

@[expose] public section

open scoped InnerProductSpace

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Cauchy–Schwarz** for the form `⟨x, T y⟩` of a positive operator `T`. -/
theorem norm_inner_apply_sq_le {T : E →L[ℂ] E} (hT : T.IsPositive) (a b : E) :
    ‖⟪a, T b⟫_ℂ‖ ^ 2 ≤ (⟪a, T a⟫_ℂ).re * (⟪b, T b⟫_ℂ).re := by
  have hsymm : ∀ x y : E, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ := hT.isSymmetric
  let c : PreInnerProductSpace.Core ℂ E :=
    { inner := fun x y => ⟪x, T y⟫_ℂ
      conj_inner_symm := fun x y => by rw [inner_conj_symm, hsymm]
      re_inner_nonneg := fun x => hT.re_inner_nonneg_right x
      add_left := fun x y z => inner_add_left _ _ _
      smul_left := fun x y r => inner_smul_left _ _ _ }
  have h := @InnerProductSpace.Core.inner_mul_inner_self_le ℂ E _ _ _ c a b
  have e : ‖⟪b, T a⟫_ℂ‖ = ‖⟪a, T b⟫_ℂ‖ := by rw [← hsymm, norm_inner_symm]
  change ‖⟪a, T b⟫_ℂ‖ * ‖⟪b, T a⟫_ℂ‖ ≤ (⟪a, T a⟫_ℂ).re * (⟪b, T b⟫_ℂ).re at h
  rwa [e, ← sq] at h

end PhysicsMath.Mathematics
