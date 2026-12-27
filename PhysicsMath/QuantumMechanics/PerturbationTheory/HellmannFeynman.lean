module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import PhysicsMath.QuantumMechanics.Foundations.Basic

/-!
# The Hellmann–Feynman theorem

For a differentiable family of Hamiltonians `H(λ)` with differentiable normalized eigenvectors
`ψ(λ)` the eigenvalue is differentiable and `E'(λ) = ⟨ψ, H'(λ) ψ⟩`. The existence of such
eigenvectors is assumed here; for `H₀ + λV` and a simple level it is proved in `Branch`.

## Main results
- `hellmann_feynman`

## Not covered
Unbounded Hamiltonians and continuous spectrum.

## References
- R. P. Feynman, *Forces in molecules*, Phys. Rev. 56, 340 (1939)
-/

@[expose] public section

open scoped InnerProductSpace Topology
open Filter

namespace PhysicsMath.QuantumMechanics.PerturbationTheory

open Foundations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Hellmann–Feynman theorem**: `dE/dλ = ⟨ψ, (dH/dλ) ψ⟩`. -/
theorem hellmann_feynman {Ham : ℝ → H →L[ℂ] H} {Ham' : H →L[ℂ] H} {ψ : ℝ → H} {ψ' : H}
    {E : ℝ → ℝ} {l₀ : ℝ} (hHam : HasDerivAt Ham Ham' l₀) (hψ : HasDerivAt ψ ψ' l₀)
    (hsymm : IsSelfAdjoint (Ham l₀)) (hn : ∀ᶠ l in 𝓝 l₀, ‖ψ l‖ = 1)
    (heig : ∀ᶠ l in 𝓝 l₀, Ham l (ψ l) = (E l : ℂ) • ψ l) :
    HasDerivAt E (⟪ψ l₀, Ham' (ψ l₀)⟫_ℂ).re l₀ := by
  have hn0 := hn.self_of_nhds
  have h0 := heig.self_of_nhds
  have hHψ : HasDerivAt (fun l => Ham l (ψ l)) (Ham' (ψ l₀) + Ham l₀ ψ') l₀ :=
    (((ContinuousLinearMap.restrictScalarsL ℂ H H ℝ ℝ).hasFDerivAt.comp_hasDerivAt l₀ hHam)
      |>.clm_apply hψ)
  have hexp := hψ.inner ℂ hHψ
  have hnorm := hψ.inner ℂ hψ
  -- the normalization is constant
  have hzero : ⟪ψ l₀, ψ'⟫_ℂ + ⟪ψ', ψ l₀⟫_ℂ = 0 := by
    have h1 : HasDerivAt (fun l => ⟪ψ l, ψ l⟫_ℂ) 0 l₀ := by
      refine (hasDerivAt_const l₀ (1 : ℂ)).congr_of_eventuallyEq (hn.mono fun l h => ?_)
      change ⟪ψ l, ψ l⟫_ℂ = 1
      rw [inner_self_eq_norm_sq_to_K, h]
      norm_num
    exact hnorm.unique h1
  have hE : E =ᶠ[𝓝 l₀] fun l => (⟪ψ l, Ham l (ψ l)⟫_ℂ).re := by
    filter_upwards [hn, heig] with l h1 h2
    rw [h2, inner_smul_right, inner_self_eq_norm_sq_to_K, h1]
    simp
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt l₀ hexp
  refine (hre.congr_of_eventuallyEq hE).congr_deriv ?_
  have hs : ⟪ψ l₀, Ham l₀ ψ'⟫_ℂ = ⟪Ham l₀ (ψ l₀), ψ'⟫_ℂ := (hsymm.isSymmetric _ _).symm
  have hsum : ⟪ψ l₀, Ham' (ψ l₀) + Ham l₀ ψ'⟫_ℂ + ⟪ψ', Ham l₀ (ψ l₀)⟫_ℂ
      = ⟪ψ l₀, Ham' (ψ l₀)⟫_ℂ := by
    rw [inner_add_right, hs, h0, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    linear_combination (E l₀ : ℂ) * hzero
  rw [Complex.reCLM_apply, hsum]

end PhysicsMath.QuantumMechanics.PerturbationTheory
