module

public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Approximate eigenvectors of symmetric operators

In finite dimension, a symmetric operator that maps some nonzero vector `ψ` to a vector of norm at
most `ε ‖ψ‖` has an eigenvalue of absolute value at most `ε`.

## Main results
- `exists_hasEigenvalue_abs_le`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Module.End

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- **An approximate eigenvector gives an eigenvalue**: if `T` is symmetric, `ψ ≠ 0` and
`‖T ψ‖ ≤ ε ‖ψ‖`, then `T` has an eigenvalue `μ` with `|μ| ≤ ε`. -/
theorem exists_hasEigenvalue_abs_le {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {ψ : E} (hψ : ψ ≠ 0)
    {ε : ℝ} (hε : ‖T ψ‖ ≤ ε * ‖ψ‖) :
    ∃ μ : ℝ, HasEigenvalue T (μ : 𝕜) ∧ |μ| ≤ ε := by
  by_contra! h
  set n := Module.finrank 𝕜 E with hn
  set b := hT.eigenvectorBasis hn.symm
  have hψpos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
  have hε0 : 0 ≤ ε := by
    have := (norm_nonneg (T ψ)).trans hε
    exact nonneg_of_mul_nonneg_left this hψpos
  have hbig : ∀ i, ε < |hT.eigenvalues hn.symm i| := fun i =>
    h _ (hT.hasEigenvalue_eigenvalues hn.symm i)
  have hcoord : ∀ i, ‖b.repr (T ψ) i‖ = |hT.eigenvalues hn.symm i| * ‖b.repr ψ i‖ := by
    intro i
    rw [hT.eigenvectorBasis_apply_self_apply hn.symm ψ i, norm_mul, RCLike.norm_ofReal]
  obtain ⟨i₀, hi₀⟩ : ∃ i, b.repr ψ i ≠ 0 := by
    by_contra! h0
    apply hψ
    apply b.repr.injective
    ext i
    simp [h0 i]
  have hlt : ε ^ 2 * ‖ψ‖ ^ 2 < ‖T ψ‖ ^ 2 := by
    rw [← b.repr.norm_map ψ, ← b.repr.norm_map (T ψ), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ _, ?_⟩
    · rw [hcoord, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε0 (hbig i).le 2) (sq_nonneg _)
    · rw [hcoord, mul_pow]
      exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (hbig i₀) hε0 two_ne_zero)
        (pow_pos (norm_pos_iff.mpr hi₀) 2)
  have hle : ‖T ψ‖ ^ 2 ≤ (ε * ‖ψ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hε 2
  rw [mul_pow] at hle
  exact absurd (hlt.trans_le hle) (lt_irrefl _)

end PhysicsMath.Mathematics
