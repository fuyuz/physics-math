module

public import PhysicsMath.Mathematics.GaussianMonomials
public import PhysicsMath.Optics.QuantumOptics.CoherentStates

/-!
# The coherent states resolve the identity

`(1/π) ∫ |⟨α|ψ⟩|² d²α = ‖ψ‖²` for every state vector `ψ`: although no two coherent states are
orthogonal, they are complete, with the measure `d²α/π` on the complex plane.

## Physical input
The oscillator of `QuantumMechanics/HarmonicOscillator/Basic.lean`.

## Main results
- `hasSum_inner_coherentState`: `⟨α|ψ⟩ = e^{-|α|²/2} ∑ ᾱⁿ ⟨n|ψ⟩/√n!`
- `integral_norm_sq_inner_coherentState`: the resolution of the identity in the weak form

## Not covered
The operator identity `(1/π) ∫ |α⟩⟨α| d²α = 1` as an integral of operators, and the representation
of operators by functions on the plane.

## References
- R. J. Glauber, *Coherent and incoherent states of the radiation field*,
  Phys. Rev. 131, 2766 (1963)
-/

@[expose] public section

open MeasureTheory SchwartzMap
open scoped InnerProductSpace ComplexConjugate SchwartzMap

namespace PhysicsMath.Optics.QuantumOptics

open Mathematics QuantumMechanics.HarmonicOscillator

variable (o : Oscillator)

/-- The overlap of a coherent state with any vector, expanded in number states. -/
theorem hasSum_inner_coherentState (α : ℂ) (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun n : ℕ => (Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * (conj α ^ n / Real.sqrt n.factorial)
        * ⟪eigenbasis o n, ψ⟫_ℂ)
      ⟪toL2 (coherentState o α), ψ⟫_ℂ := by
  refine ((eigenbasis o).hasSum_inner_mul_inner (toL2 (coherentState o α)) ψ).congr_fun
    fun n => ?_
  rw [← inner_conj_symm (toL2 (coherentState o α)), inner_eigenbasis_coherentState, map_mul,
    map_div₀, map_pow, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_ofReal,
    ← Complex.ofReal_neg, ← Complex.ofReal_exp]

/-- **Resolution of the identity**: `∫ |⟨α|ψ⟩|² d²α = π ‖ψ‖²`, where `d²α` is the area element of
the complex plane. -/
theorem integral_norm_sq_inner_coherentState (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    (Real.pi)⁻¹ * ∫ α : ℂ, ‖⟪toL2 (coherentState o α), ψ⟫_ℂ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  have hπ : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  set g : ℂ → ℂ := fun z => ⟪toL2 (coherentState o (conj z)), ψ⟫_ℂ / Real.sqrt Real.pi with hg
  have hsum : ∀ z : ℂ, HasSum (fun n => ⟪eigenbasis o n, ψ⟫_ℂ * gaussianMonomial n z) (g z) := by
    intro z
    refine ((hasSum_inner_coherentState o (conj z) ψ).div_const _).congr_fun fun n => ?_
    rw [gaussianMonomial, RCLike.norm_conj, Complex.conj_conj, Real.sqrt_mul Real.pi_pos.le,
      Complex.ofReal_mul]
    ring
  have h := integral_norm_sq_of_hasSum_orthonormal memLp_gaussianMonomial
    integral_conj_gaussianMonomial_mul ((eigenbasis o).hasSum_norm_inner_sq ψ).summable hsum
  rw [((eigenbasis o).hasSum_norm_inner_sq ψ).tsum_eq] at h
  have hconj : ∫ z : ℂ, ‖⟪toL2 (coherentState o (conj z)), ψ⟫_ℂ‖ ^ 2
      = ∫ α : ℂ, ‖⟪toL2 (coherentState o α), ψ⟫_ℂ‖ ^ 2 :=
    Complex.conjLIE.measurePreserving.integral_comp
      Complex.conjLIE.toHomeomorph.measurableEmbedding
      fun α => ‖⟪toL2 (coherentState o α), ψ⟫_ℂ‖ ^ 2
  have hpt : ∀ z : ℂ, ‖g z‖ ^ 2
      = (Real.pi)⁻¹ * ‖⟪toL2 (coherentState o (conj z)), ψ⟫_ℂ‖ ^ 2 := by
    intro z
    rw [hg, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
      Real.sq_sqrt Real.pi_pos.le, div_eq_inv_mul]
  simp only [hpt] at h
  rw [integral_const_mul, hconj] at h
  exact h

end PhysicsMath.Optics.QuantumOptics
