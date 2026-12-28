module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PhysicsMath.QuantumMechanics.Composite.Basic

/-!
# The no-cloning theorem

No linear isometry of `H ⊗ H` copies every unknown state `ψ` of the first factor onto a second
system that starts in a fixed blank vector `e`, if `dim H ≥ 2`. The reason is that an isometry
preserves inner products, and copying would give `⟪ψ, φ⟫ = ⟪ψ, φ⟫²`.

Cloning devices that use an auxiliary system, and approximate cloning, are not covered.

## Main results
- `no_cloning`

## References
- W. K. Wootters, W. H. Zurek, *A single quantum cannot be cloned*, Nature 299, 802 (1982)
- D. Dieks, *Communication by EPR devices*, Phys. Lett. A 92, 271 (1982)
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct

namespace PhysicsMath.QuantumMechanics.Composite

open Foundations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **No-cloning theorem**: if `dim H ≥ 2`, there are no blank vector `e` and linear isometry `U`
with `U (ψ ⊗ e) = ψ ⊗ ψ` for all unit vectors `ψ`. -/
theorem no_cloning (hdim : 2 ≤ Module.finrank ℂ H) (e : H) :
    ¬ ∃ U : H ⊗[ℂ] H →ₗᵢ[ℂ] H ⊗[ℂ] H, ∀ ψ : State H, U (ψ.vec ⊗ₜ e) = ψ.vec ⊗ₜ ψ.vec := by
  rintro ⟨U, hU⟩
  have : FiniteDimensional ℂ H := Module.finite_of_finrank_pos (by lia)
  have hb := (stdOrthonormalBasis ℂ H).orthonormal
  set a := stdOrthonormalBasis ℂ H ⟨0, by lia⟩ with ha
  set b := stdOrthonormalBasis ℂ H ⟨1, by lia⟩ with hb'
  have haa : ⟪a, a⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, ha, hb.1]
    simp
  have hbb : ⟪b, b⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hb', hb.1]
    simp
  have hab : ⟪a, b⟫_ℂ = 0 := hb.2 (by simp)
  have hba : ⟪b, a⟫_ℂ = 0 := hb.2 (by simp)
  set c : H := (3 / 5 : ℂ) • a + (4 / 5 : ℂ) • b with hc
  have hac : ⟪a, c⟫_ℂ = 3 / 5 := by
    rw [hc, inner_add_right, inner_smul_right, inner_smul_right, haa, hab]
    ring
  have hcc : ⟪c, c⟫_ℂ = 1 := by
    simp only [hc, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, haa, hbb,
      hab, hba, map_div₀, map_ofNat]
    norm_num
  have hcn : ‖c‖ = 1 := by
    rw [@norm_eq_sqrt_re_inner ℂ, hcc]
    simp
  let ψ : State H := ⟨a, hb.1 _⟩
  let φ : State H := ⟨c, hcn⟩
  have key : ∀ χ ξ : State H, ⟪χ.vec, ξ.vec⟫_ℂ * ⟪e, e⟫_ℂ = ⟪χ.vec, ξ.vec⟫_ℂ ^ 2 := by
    intro χ ξ
    have h := U.inner_map_map (χ.vec ⊗ₜ e) (ξ.vec ⊗ₜ e)
    rw [hU, hU, TensorProduct.inner_tmul, TensorProduct.inner_tmul] at h
    rw [sq, h]
  have he : ⟪e, e⟫_ℂ = 1 := by
    have h := key ψ ψ
    change ⟪a, a⟫_ℂ * ⟪e, e⟫_ℂ = ⟪a, a⟫_ℂ ^ 2 at h
    rwa [haa, one_mul, one_pow] at h
  have h := key ψ φ
  change ⟪a, c⟫_ℂ * ⟪e, e⟫_ℂ = ⟪a, c⟫_ℂ ^ 2 at h
  rw [hac, he] at h
  norm_num at h

end PhysicsMath.QuantumMechanics.Composite
