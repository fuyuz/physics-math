module

public import Mathlib.Analysis.Matrix.PosDef

/-!
# Two facts on positive semidefinite matrices

## Main results
- `posSemidef_of_forall_eigenvalue_nonneg`: a Hermitian matrix without negative eigenvalues is
  positive semidefinite
- `mulVec_eq_zero_of_sum_posSemidef`: a sum of positive semidefinite matrices annihilates a vector
  only if every summand does
- `exists_pos_star_dotProduct_self`
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace PhysicsMath.Mathematics

variable {m : Type*} [Fintype m]

/-- A Hermitian matrix is positive semidefinite if no eigenvalue is negative. -/
theorem posSemidef_of_forall_eigenvalue_nonneg [DecidableEq m] {M : Matrix m m ℂ}
    (hM : M.IsHermitian) (h : ∀ (μ : ℝ) (v : m → ℂ), v ≠ 0 → M *ᵥ v = (μ : ℂ) • v → 0 ≤ μ) :
    M.PosSemidef := by
  refine hM.posSemidef_iff_eigenvalues_nonneg.2 fun i => h _ (hM.eigenvectorBasis i) ?_ ?_
  · intro h0
    refine hM.eigenvectorBasis.orthonormal.ne_zero i ?_
    exact (WithLp.ofLp_eq_zero 2).1 h0
  · rw [hM.mulVec_eigenvectorBasis, Complex.coe_smul]

/-- If a sum of positive semidefinite matrices annihilates `v`, so does every summand. -/
theorem mulVec_eq_zero_of_sum_posSemidef {ι : Type*} {s : Finset ι} {P : ι → Matrix m m ℂ}
    (hP : ∀ i ∈ s, (P i).PosSemidef) {v : m → ℂ} (h : (∑ i ∈ s, P i) *ᵥ v = 0) {i : ι}
    (hi : i ∈ s) : P i *ᵥ v = 0 := by
  have hsum : ∑ j ∈ s, star v ⬝ᵥ (P j *ᵥ v) = 0 := by
    rw [← dotProduct_sum, ← sum_mulVec, h, dotProduct_zero]
  exact (hP i hi).dotProduct_mulVec_zero_iff.1
    ((sum_eq_zero_iff_of_nonneg fun j hj => (hP j hj).dotProduct_mulVec_nonneg v).1 hsum i hi)

/-- The square of the norm of a nonzero vector is a positive real number. -/
theorem exists_pos_star_dotProduct_self {v : m → ℂ} (hv : v ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ star v ⬝ᵥ v = r := by
  obtain ⟨hre, him⟩ := Complex.pos_iff.1 (dotProduct_star_self_pos_iff.2 hv)
  exact ⟨_, hre, Complex.ext rfl (by rw [Complex.ofReal_im, ← him])⟩

end PhysicsMath.Mathematics
