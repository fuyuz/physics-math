module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# A unitary matrix keeps the sum of the squared moduli

## Main results
- `sum_norm_sq_mulVec`
-/

@[expose] public section

open Matrix Complex

namespace PhysicsMath.Mathematics

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **A unitary matrix keeps the sum of the squared moduli**: `∑ᵢ |(Uv)ᵢ|² = ∑ᵢ |vᵢ|²`. -/
theorem sum_norm_sq_mulVec {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) (v : n → ℂ) :
    ∑ i, ‖(U *ᵥ v) i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  have hnorm : ∀ w : n → ℂ, ((∑ i, ‖w i‖ ^ 2 : ℝ) : ℂ) = star w ⬝ᵥ w := fun w => by
    rw [ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Complex.sq_norm, normSq_eq_conj_mul_self, Pi.star_apply, starRingEnd_apply]
  have hU' : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hU
  apply ofReal_injective
  rw [hnorm, hnorm, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hU', one_mulVec]

end PhysicsMath.Mathematics
