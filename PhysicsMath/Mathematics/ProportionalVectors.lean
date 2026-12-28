module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.LinearAlgebra.Center

/-!
# Vectors that are multiples of each other

Two facts of linear algebra. No physical assumption is used.

## Main results
- `exists_forall_eq_smul`: a linear map that sends every vector of a subspace to a multiple of
  itself multiplies all of them by the same number
- `exists_eq_smul_of_sum_rankOne_eq`: if `∑ k, |u k⟩⟨u k| = |ψ⟩⟨ψ|`, every `u k` is a multiple
  of `ψ`
-/

@[expose] public section

open InnerProductSpace
open scoped InnerProductSpace

namespace PhysicsMath.Mathematics

/-- If a linear map sends every vector of a subspace `S` to a multiple of itself, the factor is the
same for all vectors of `S`. -/
theorem exists_forall_eq_smul {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (T : M →ₗ[K] M) (S : Submodule K M) (h : ∀ v ∈ S, ∃ c : K, T v = c • v) :
    ∃ c : K, ∀ v ∈ S, T v = c • v := by
  have hS : ∀ v ∈ S, T v ∈ S := fun v hv => by
    obtain ⟨c, hc⟩ := h v hv
    exact hc ▸ S.smul_mem c hv
  obtain ⟨c, hc⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent
    (f := T.restrict hS) fun v hli => by
      obtain ⟨c, hc⟩ := h v v.2
      have hv : T.restrict hS v = c • v := Subtype.ext hc
      have h0 := LinearIndependent.pair_iff.mp hli c (-1) (by rw [hv, neg_one_smul, add_neg_cancel])
      exact one_ne_zero (neg_eq_zero.mp h0.2)
  exact ⟨c, fun v hv => congrArg Subtype.val (LinearMap.congr_fun hc ⟨v, hv⟩)⟩

/-- If `∑ k, |u k⟩⟨u k| = |ψ⟩⟨ψ|`, every `u k` is a multiple of `ψ`. In quantum mechanics: a pure
state cannot be written as a mixture of other states. -/
theorem exists_eq_smul_of_sum_rankOne_eq {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [Fintype ι] (u : ι → H) (ψ : H)
    (h : ∑ k, rankOne 𝕜 (u k) (u k) = rankOne 𝕜 ψ ψ) (k : ι) : ∃ c : 𝕜, u k = c • ψ := by
  have hmem : u k ∈ (𝕜 ∙ ψ)ᗮᗮ := by
    refine (Submodule.mem_orthogonal _ _).mpr fun v hv => ?_
    have hψ : ⟪ψ, v⟫_𝕜 = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv
    have h1 := congrArg (fun T : H →L[𝕜] H => RCLike.re ⟪v, T v⟫_𝕜) h
    simp only [_root_.sum_apply, rankOne_apply, inner_sum, inner_smul_right, hψ, zero_mul,
      map_zero, map_sum] at h1
    have hterm : ∀ j, RCLike.re (⟪u j, v⟫_𝕜 * ⟪v, u j⟫_𝕜) = ‖⟪v, u j⟫_𝕜‖ ^ 2 := fun j => by
      rw [← inner_conj_symm (u j) v, RCLike.conj_mul]
      norm_cast
    simp only [hterm] at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp h1 k
      (Finset.mem_univ k)
    simpa using h2
  rw [Submodule.orthogonal_orthogonal] at hmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  exact ⟨c, hc.symm⟩

end PhysicsMath.Mathematics
