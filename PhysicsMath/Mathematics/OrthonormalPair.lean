module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The plane spanned by two orthonormal vectors

Pure linear algebra; no physical assumption is used.

## Main results
- `inner_add_smul_add_smul`: the inner product of two vectors of the plane in coordinates
- `norm_sq_smul_sub_inner_smul`: `‖v‖² x - ⟪x, v⟫ v` in coordinates
-/

@[expose] public section

open scoped InnerProductSpace

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P Q : E}

/-- The inner product of two vectors of the plane of the orthonormal vectors `P` and `Q`. -/
theorem inner_add_smul_add_smul (hP : ‖P‖ = 1) (hQ : ‖Q‖ = 1) (h : ⟪P, Q⟫_ℝ = 0)
    (α β γ δ : ℝ) : ⟪α • P + β • Q, γ • P + δ • Q⟫_ℝ = α * γ + β * δ := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hP, hQ, h, real_inner_comm P Q]
  ring

/-- `‖v‖² x - ⟪x, v⟫ v` for two vectors `x`, `v` of the plane: the "BAC − CAB" expression of
`v × (x × v)`, without a cross product. -/
theorem norm_sq_smul_sub_inner_smul (hP : ‖P‖ = 1) (hQ : ‖Q‖ = 1) (h : ⟪P, Q⟫_ℝ = 0)
    (α β γ δ : ℝ) :
    ‖γ • P + δ • Q‖ ^ 2 • (α • P + β • Q)
        - ⟪α • P + β • Q, γ • P + δ • Q⟫_ℝ • (γ • P + δ • Q)
      = ((α * δ - β * γ) * δ) • P + (-((α * δ - β * γ) * γ)) • Q := by
  rw [← real_inner_self_eq_norm_sq, inner_add_smul_add_smul hP hQ h,
    inner_add_smul_add_smul hP hQ h]
  module

end PhysicsMath.Mathematics
