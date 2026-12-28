module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PhysicsMath.QuantumMechanics.Composite.Basic

/-!
# The no-cloning theorem

A cloning device is a linear isometry `U` that acts on a system in the state `ψ` and on the rest,
which starts in a fixed state `e` and contains the blank system and the machine. Afterwards there
are two systems in the state `ψ`, and the machine is in some state `a`: `U (ψ ⊗ e) = ψ ⊗ ψ ⊗ a`.
The state `a` may depend on `ψ`, in particular by a phase.

Because an isometry preserves inner products, two states that the same device clones are orthogonal
or equal up to a phase. So no device clones all states of a system with at least two dimensions.

Approximate cloning is not covered.

## Main results
- `inner_eq_zero_or_norm_inner_eq_one_of_clone`
- `no_cloning`

## References
- W. K. Wootters, W. H. Zurek, *A single quantum cannot be cloned*, Nature 299, 802 (1982)
- D. Dieks, *Communication by EPR devices*, Phys. Lett. A 92, 271 (1982)
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct

namespace PhysicsMath.QuantumMechanics.Composite

open Foundations

variable {H E K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {e : E}

/-- **Two states that the same device clones** are orthogonal or equal up to a phase. -/
theorem inner_eq_zero_or_norm_inner_eq_one_of_clone (he : e ≠ 0)
    (U : H ⊗[ℂ] E →ₗᵢ[ℂ] (H ⊗[ℂ] H) ⊗[ℂ] K) {ψ φ : State H} {a b : K}
    (hψ : U (ψ.vec ⊗ₜ e) = (ψ.vec ⊗ₜ ψ.vec) ⊗ₜ a)
    (hφ : U (φ.vec ⊗ₜ e) = (φ.vec ⊗ₜ φ.vec) ⊗ₜ b) :
    ⟪ψ.vec, φ.vec⟫_ℂ = 0 ∨ ‖⟪ψ.vec, φ.vec⟫_ℂ‖ = 1 := by
  have ha : ‖a‖ = ‖e‖ := by
    simpa [TensorProduct.norm_tmul, ψ.norm_vec, hψ] using U.norm_map (ψ.vec ⊗ₜ e)
  have hb : ‖b‖ = ‖e‖ := by
    simpa [TensorProduct.norm_tmul, φ.norm_vec, hφ] using U.norm_map (φ.vec ⊗ₜ e)
  have h := LinearIsometry.inner_map_map (𝕜 := ℂ) (E := H ⊗[ℂ] E) (E' := (H ⊗[ℂ] H) ⊗[ℂ] K) U
    (ψ.vec ⊗ₜ e) (φ.vec ⊗ₜ e)
  rw [hψ, hφ] at h
  replace h := congrArg norm h
  simp only [TensorProduct.inner_tmul, norm_mul, inner_self_eq_norm_sq_to_K, norm_pow,
    RCLike.norm_ofReal, abs_norm] at h
  have h1 : ‖⟪ψ.vec, φ.vec⟫_ℂ‖ ≤ 1 := by
    simpa [ψ.norm_vec, φ.norm_vec] using norm_inner_le_norm (𝕜 := ℂ) ψ.vec φ.vec
  have h2 : ‖⟪a, b⟫_ℂ‖ ≤ ‖e‖ ^ 2 := by
    simpa [ha, hb, sq] using norm_inner_le_norm (𝕜 := ℂ) a b
  have he2 : 0 < ‖e‖ ^ 2 := pow_pos (norm_pos_iff.mpr he) 2
  refine or_iff_not_imp_left.mpr fun h0 => h1.antisymm ?_
  have hp := norm_pos_iff.mpr h0
  refine le_of_mul_le_mul_right ?_ (mul_pos hp he2)
  calc 1 * (‖⟪ψ.vec, φ.vec⟫_ℂ‖ * ‖e‖ ^ 2)
      = ‖⟪ψ.vec, φ.vec⟫_ℂ‖ * ‖⟪ψ.vec, φ.vec⟫_ℂ‖ * ‖⟪a, b⟫_ℂ‖ := by rw [one_mul, h]
    _ ≤ ‖⟪ψ.vec, φ.vec⟫_ℂ‖ * ‖⟪ψ.vec, φ.vec⟫_ℂ‖ * ‖e‖ ^ 2 := by gcongr
    _ = ‖⟪ψ.vec, φ.vec⟫_ℂ‖ * (‖⟪ψ.vec, φ.vec⟫_ℂ‖ * ‖e‖ ^ 2) := mul_assoc _ _ _

/-- **No-cloning theorem**: if `H` has two orthogonal states, no device clones all states of `H`,
whatever the machine is and whatever happens to it. -/
theorem no_cloning {χ ξ : State H} (hχξ : ⟪χ.vec, ξ.vec⟫_ℂ = 0) (he : e ≠ 0)
    (U : H ⊗[ℂ] E →ₗᵢ[ℂ] (H ⊗[ℂ] H) ⊗[ℂ] K) :
    ¬ ∀ ψ : State H, ∃ a : K, U (ψ.vec ⊗ₜ e) = (ψ.vec ⊗ₜ ψ.vec) ⊗ₜ a := by
  intro hU
  have hn : ‖(3 / 5 : ℂ) • χ.vec + (4 / 5 : ℂ) • ξ.vec‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [@norm_add_sq ℂ, inner_smul_left, inner_smul_right, hχξ, norm_smul, norm_smul, χ.norm_vec,
      ξ.norm_vec]
    norm_num
  have hi : ⟪χ.vec, (3 / 5 : ℂ) • χ.vec + (4 / 5 : ℂ) • ξ.vec⟫_ℂ = 3 / 5 := by
    rw [inner_add_right, inner_smul_right, inner_smul_right, hχξ, inner_self_eq_norm_sq_to_K,
      χ.norm_vec]
    norm_num
  obtain ⟨a, ha⟩ := hU χ
  obtain ⟨b, hb⟩ := hU ⟨_, hn⟩
  rcases inner_eq_zero_or_norm_inner_eq_one_of_clone he U ha hb with h | h
  · rw [hi] at h
    norm_num at h
  · rw [hi] at h
    norm_num at h

/-- The no-cloning theorem for a space of at least two dimensions. -/
theorem no_cloning_of_two_le_finrank (hdim : 2 ≤ Module.finrank ℂ H) (he : e ≠ 0)
    (U : H ⊗[ℂ] E →ₗᵢ[ℂ] (H ⊗[ℂ] H) ⊗[ℂ] K) :
    ¬ ∀ ψ : State H, ∃ a : K, U (ψ.vec ⊗ₜ e) = (ψ.vec ⊗ₜ ψ.vec) ⊗ₜ a := by
  have : FiniteDimensional ℂ H := Module.finite_of_finrank_pos (by lia)
  have hb := (stdOrthonormalBasis ℂ H).orthonormal
  exact no_cloning (χ := ⟨_, hb.1 ⟨0, by lia⟩⟩) (ξ := ⟨_, hb.1 ⟨1, by lia⟩⟩)
    (hb.2 (by simp)) he U

end PhysicsMath.QuantumMechanics.Composite
