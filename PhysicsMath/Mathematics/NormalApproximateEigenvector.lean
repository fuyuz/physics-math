module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Approximate eigenvectors of normal operators

In finite dimension, a normal operator that maps some nonzero vector `ψ` to a vector of norm at
most `ε ‖ψ‖` has an eigenvalue of absolute value at most `ε`. So for normal operators, unlike
for general ones, an approximate eigenvector is always close to an eigenvalue. Pure mathematics;
no physical assumption is used.

## Main results
- `exists_hasEigenvalue_norm_le_of_isStarNormal`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Module.End
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- **An approximate eigenvector of a normal operator gives an eigenvalue**: if `N† N = N N†`,
`ψ ≠ 0` and `‖N ψ‖ ≤ ε ‖ψ‖`, then `N` has an eigenvalue `μ` with `‖μ‖ ≤ ε`. -/
theorem exists_hasEigenvalue_norm_le_of_isStarNormal {N : E →ₗ[ℂ] E}
    (hN : Commute N.adjoint N) {ψ : E} (hψ : ψ ≠ 0) {ε : ℝ} (hε : ‖N ψ‖ ≤ ε * ‖ψ‖) :
    ∃ μ : ℂ, HasEigenvalue N μ ∧ ‖μ‖ ≤ ε := by
  set S : E →ₗ[ℂ] E := N.adjoint ∘ₗ N with hSdef
  have hS : S.IsSymmetric := N.isSymmetric_adjoint_comp_self
  have hSinner : ∀ v : E, ⟪v, S v⟫_ℂ = ((‖N v‖ : ℂ)) ^ 2 := fun v => by
    rw [hSdef, LinearMap.comp_apply, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    rfl
  have hψpos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
  have hε0 : 0 ≤ ε := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hε) hψpos
  -- an eigenvalue of `N† N` below `ε²`
  have hmin : ∃ l : ℝ, HasEigenvalue S (l : ℂ) ∧ l ≤ ε ^ 2 := by
    by_contra! h
    set n := Module.finrank ℂ E with hn
    set b := hS.eigenvectorBasis hn.symm
    have hbig : ∀ i, ε ^ 2 < hS.eigenvalues hn.symm i := fun i =>
      h _ (hS.hasEigenvalue_eigenvalues hn.symm i)
    have hsum : ‖N ψ‖ ^ 2 = ∑ i, hS.eigenvalues hn.symm i * ‖b.repr ψ i‖ ^ 2 := by
      have h1 : ⟪ψ, S ψ⟫_ℂ
          = ((∑ i, hS.eigenvalues hn.symm i * ‖b.repr ψ i‖ ^ 2 : ℝ) : ℂ) := by
        rw [← b.repr.inner_map_map, PiLp.inner_apply, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hS.eigenvectorBasis_apply_self_apply hn.symm ψ i, RCLike.inner_apply, mul_assoc,
          Complex.mul_conj']
        push_cast
        rfl
      rw [hSinner] at h1
      exact_mod_cast h1
    obtain ⟨i₀, hi₀⟩ : ∃ i, b.repr ψ i ≠ 0 := by
      by_contra! h0
      exact hψ (b.repr.injective (by ext i; simp [h0 i]))
    have hlt : ε ^ 2 * ‖ψ‖ ^ 2 < ‖N ψ‖ ^ 2 := by
      rw [hsum, ← b.repr.norm_map ψ, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      exact Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right (hbig i).le (sq_nonneg _))
        ⟨i₀, Finset.mem_univ _, mul_lt_mul_of_pos_right (hbig i₀)
          (pow_pos (norm_pos_iff.mpr hi₀) 2)⟩
    have := pow_le_pow_left₀ (norm_nonneg _) hε 2
    rw [mul_pow] at this
    exact absurd hlt (not_lt.mpr this)
  obtain ⟨l, hl, hlε⟩ := hmin
  -- `N` leaves the eigenspace invariant
  have hcomm : Commute S N := hN.mul_left (Commute.refl N)
  have hmaps : ∀ v ∈ eigenspace S (l : ℂ), N v ∈ eigenspace S (l : ℂ) := fun v hv => by
    rw [mem_eigenspace_iff] at hv ⊢
    have := LinearMap.congr_fun hcomm.eq v
    simp only [mul_apply_eq_comp] at this
    rw [this, hv, map_smul]
  have : Nontrivial (eigenspace S (l : ℂ)) := Submodule.nontrivial_iff_ne_bot.mpr hl
  obtain ⟨μ, hμ⟩ := exists_eigenvalue (N.restrict hmaps)
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv0 : (v : E) ≠ 0 := fun h => hv.2 (Subtype.ext h)
  have hNv : N v = μ • (v : E) := congrArg Subtype.val hv.apply_eq_smul
  refine ⟨μ, hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr hNv, hv0⟩, ?_⟩
  have hSv : S v = (l : ℂ) • (v : E) := mem_eigenspace_iff.mp v.2
  have h1 : ‖N v‖ ^ 2 = l * ‖(v : E)‖ ^ 2 := by
    have := hSinner v
    rw [hSv, inner_smul_right, inner_self_eq_norm_sq_to_K] at this
    have e : ((‖(v : E)‖ : ℂ)) = (RCLike.ofReal ‖(v : E)‖ : ℂ) := rfl
    rw [← e] at this
    exact_mod_cast this.symm
  rw [hNv, norm_smul, mul_pow] at h1
  have h2 : ‖μ‖ ^ 2 = l := mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv0)) h1
  exact (sq_le_sq₀ (norm_nonneg _) hε0).mp (h2 ▸ hlε)

end PhysicsMath.Mathematics
