module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Operators and their matrix elements in an orthonormal basis

Pure linear algebra; no physical assumption is used.

## Main results
- `op_ext_basis`: operators with the same matrix elements are equal
- `eq_sum_inner_smul_rankOne`: an operator is the sum of its matrix elements
-/

@[expose] public section

open InnerProductSpace
open scoped InnerProductSpace

namespace PhysicsMath.Mathematics

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]
variable (b : OrthonormalBasis ι ℂ H)

/-- Operators with the same matrix elements are equal. -/
theorem op_ext_basis {S T : H →L[ℂ] H} (h : ∀ a d, ⟪b a, S (b d)⟫_ℂ = ⟪b a, T (b d)⟫_ℂ) :
    S = T :=
  ContinuousLinearMap.coe_inj.mp <| b.toBasis.ext fun d => by
    refine b.repr.injective (PiLp.ext fun a => ?_)
    simpa only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe,
      b.repr_apply_apply] using h a d

/-- An operator is the sum of its matrix elements. -/
theorem eq_sum_inner_smul_rankOne (X : H →L[ℂ] H) :
    X = ∑ d, ∑ a, ⟪b a, X (b d)⟫_ℂ • rankOne ℂ (b a) (b d) := by
  classical
  refine op_ext_basis b fun a d => ?_
  simp [rankOne_apply, inner_sum, inner_smul_right, b.inner_eq_ite]

end PhysicsMath.Mathematics
