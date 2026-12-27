module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import PhysicsMath.QuantumMechanics.PerturbationTheory.Branch

/-!
# First-order perturbation theory of a degenerate level

If an eigenvalue `E(λ)` of `H₀ + λV` with `E(0) = E₀` is differentiable at `0` and has an
eigenvector `ψ(λ)` that is continuous at `0`, then `ψ(0)` is an eigenvector of the perturbation
restricted to the level, `P V ψ(0) = E'(0) ψ(0)`, where `P` is the orthogonal projection onto the
eigenspace of `H₀`. So the first-order shifts are eigenvalues of `V` restricted to the level, and
only the eigenvectors of this restriction can be continued to `λ ≠ 0`.

The level may be degenerate. The branch is **assumed** here; that analytic branches exist through a
degenerate level (Rellich's theorem) is not proved, nor that every eigenvalue of the restriction
belongs to a branch.

## Main results
- `inner_perturbation_eq_of_branch`: `⟨χ, V ψ(0)⟩ = E'(0) ⟨χ, ψ(0)⟩` for `χ` in the level
- `starProjection_perturbation_of_branch`: `P V ψ(0) = E'(0) ψ(0)`

## References
- J. J. Sakurai, *Modern Quantum Mechanics*, §5.2
-/

@[expose] public section

open scoped InnerProductSpace Topology
open Filter

namespace PhysicsMath.QuantumMechanics.PerturbationTheory

open Foundations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable {H₀ V : Observable H} {E₀ E₁ : ℝ} {E : ℝ → ℝ} {ψ : ℝ → H}

omit [FiniteDimensional ℂ H] in
/-- **The first-order shift from inside the level**: `⟨χ, V ψ(0)⟩ = E'(0) ⟨χ, ψ(0)⟩` for every
eigenvector `χ` of `H₀` with the energy `E₀`. -/
theorem inner_perturbation_eq_of_branch (hψ : ContinuousAt ψ 0) (hE : HasDerivAt E E₁ 0)
    (h0 : E 0 = E₀) (heig : ∀ᶠ l in 𝓝 0, perturbed H₀ V l (ψ l) = (E l : ℂ) • ψ l) {χ : H}
    (hχ : (H₀ : H →L[ℂ] H) χ = (E₀ : ℂ) • χ) :
    ⟪χ, (V : H →L[ℂ] H) (ψ 0)⟫_ℂ = (E₁ : ℂ) * ⟪χ, ψ 0⟫_ℂ := by
  have h1 : Tendsto (fun l => ⟪χ, (V : H →L[ℂ] H) (ψ l)⟫_ℂ) (𝓝[≠] 0)
      (𝓝 ⟪χ, (V : H →L[ℂ] H) (ψ 0)⟫_ℂ) := by
    have : ContinuousAt (fun l => ⟪χ, (V : H →L[ℂ] H) (ψ l)⟫_ℂ) 0 :=
      continuousAt_const.inner ((V : H →L[ℂ] H).continuous.continuousAt.comp hψ)
    exact this.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun l => (slope E 0 l : ℂ) * ⟪χ, ψ l⟫_ℂ) (𝓝[≠] 0)
      (𝓝 ((E₁ : ℂ) * ⟪χ, ψ 0⟫_ℂ)) := by
    refine Tendsto.mul ?_ ?_
    · exact (Complex.continuous_ofReal.tendsto _).comp (hasDerivAt_iff_tendsto_slope.mp hE)
    · exact (continuousAt_const.inner hψ).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [heig.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with l hl hne
  have hl0 : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
  have h3 := congrArg (fun v => ⟪χ, v⟫_ℂ) hl
  have hs : ⟪χ, (H₀ : H →L[ℂ] H) (ψ l)⟫_ℂ = ⟪(H₀ : H →L[ℂ] H) χ, ψ l⟫_ℂ :=
    (H₀.2.isSymmetric χ _).symm
  simp only [perturbed, add_apply, smul_apply, inner_add_right, inner_smul_right, hs, hχ,
    inner_smul_left, Complex.conj_ofReal] at h3
  rw [slope_def_field, h0, sub_zero, Complex.ofReal_div, Complex.ofReal_sub, div_mul_eq_mul_div,
    div_eq_iff hl0]
  linear_combination -h3

/-- **First-order degenerate perturbation theory**: `P V ψ(0) = E'(0) ψ(0)` with the orthogonal
projection `P` onto the unperturbed level. -/
theorem starProjection_perturbation_of_branch (hψ : ContinuousAt ψ 0) (hE : HasDerivAt E E₁ 0)
    (h0 : E 0 = E₀) (heig : ∀ᶠ l in 𝓝 0, perturbed H₀ V l (ψ l) = (E l : ℂ) • ψ l) :
    (Module.End.eigenspace ((H₀ : H →L[ℂ] H) : H →ₗ[ℂ] H) E₀).starProjection
        ((V : H →L[ℂ] H) (ψ 0))
      = (E₁ : ℂ) • ψ 0 := by
  have hmem : ψ 0 ∈ Module.End.eigenspace ((H₀ : H →L[ℂ] H) : H →ₗ[ℂ] H) E₀ := by
    rw [Module.End.mem_eigenspace_iff]
    have := heig.self_of_nhds
    simpa [perturbed, h0] using this
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.smul_mem _ _ hmem)
    fun χ hχ => ?_
  have h1 := inner_perturbation_eq_of_branch hψ hE h0 heig (Module.End.mem_eigenspace_iff.mp hχ)
  have h2 : ⟪χ, (V : H →L[ℂ] H) (ψ 0) - (E₁ : ℂ) • ψ 0⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_smul_right, h1, sub_self]
  rw [← inner_conj_symm, h2, map_zero]

end PhysicsMath.QuantumMechanics.PerturbationTheory
