module

public import PhysicsMath.Mathematics.PositiveCauchySchwarz
public import PhysicsMath.ParticlePhysics.NeutralMesons.Basic

/-!
# Two decaying states are not orthogonal

Eigenvectors of `M - iΓ/2` belong to an operator that is not self-adjoint and need not be
orthogonal. Their scalar product is fixed by the decays: for eigenvectors `a`, `b` with the
eigenvalues `λ_a`, `λ_b`, `⟨a, Γ b⟩ = i (λ_b - conj λ_a) ⟨a, b⟩` (Bell and Steinberger), and
therefore, for unit vectors, `|⟨a, b⟩|² ((m_a - m_b)² + ((Γ_a + Γ_b)/2)²) ≤ Γ_a Γ_b`
(Lee and Wolfenstein), where `λ = m - iΓ/2`. Both hold in every dimension, and use no symmetry.

## Physical assumptions
The equation of motion `iħ ψ' = (M - iΓ/2) ψ` with self-adjoint `M` and `Γ ≥ 0`, an input.

## Main results
- `inner_decayOperator_eigenvector`: the relation of Bell and Steinberger
- `decayWidth_eq_of_eigenvector`: the width of a unit eigenvector is `⟨a, Γ a⟩`
- `norm_inner_sq_mul_le`: the bound of Lee and Wolfenstein

## Not covered
The relation is not split into the sum over the final states of the decays.

## References
- J. S. Bell, J. Steinberger, *Weak interactions of kaons*, in Proceedings of the Oxford
  International Conference on Elementary Particles 1965, Rutherford Laboratory (1966)
- T. D. Lee, L. Wolfenstein, *Analysis of CP-noninvariant interactions and the K₁⁰, K₂⁰ system*,
  Phys. Rev. 138, B1490 (1965)
-/

@[expose] public section

open Complex
open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.ParticlePhysics.NeutralMesons

open PhysicsMath.Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M Γ : H →L[ℂ] H} {a b : H} {za zb : ℂ}

/-- **Bell and Steinberger**: `⟨a, Γ b⟩ = i (λ_b - conj λ_a) ⟨a, b⟩` for eigenvectors of
`M - iΓ/2`. -/
theorem inner_decayOperator_eigenvector (hM : IsSelfAdjoint M) (hΓ : IsSelfAdjoint Γ)
    (ha : effectiveHamiltonian M Γ a = za • a) (hb : effectiveHamiltonian M Γ b = zb • b) :
    ⟪a, Γ b⟫_ℂ = I * (zb - conj za) * ⟪a, b⟫_ℂ := by
  have h1 : ⟪a, effectiveHamiltonian M Γ b⟫_ℂ = zb * ⟪a, b⟫_ℂ := by rw [hb, inner_smul_right]
  have h2 : ⟪effectiveHamiltonian M Γ a, b⟫_ℂ = conj za * ⟪a, b⟫_ℂ := by rw [ha, inner_smul_left]
  have hMs : ⟪M a, b⟫_ℂ = ⟪a, M b⟫_ℂ := hM.isSymmetric a b
  have hΓs : ⟪Γ a, b⟫_ℂ = ⟪a, Γ b⟫_ℂ := hΓ.isSymmetric a b
  have hc : conj (I / 2) = -(I / 2) := by rw [map_div₀, conj_I, map_ofNat, neg_div]
  simp only [effectiveHamiltonian, sub_apply, smul_apply, inner_sub_right,
    inner_smul_right] at h1
  simp only [effectiveHamiltonian, sub_apply, smul_apply, inner_sub_left,
    inner_smul_left, hc, hMs, hΓs] at h2
  linear_combination I * h1 - I * h2 + ⟪a, Γ b⟫_ℂ * I_sq

/-- The width `-2 Im λ` of a unit eigenvector is `⟨a, Γ a⟩`. -/
theorem decayWidth_eq_of_eigenvector (hM : IsSelfAdjoint M) (hΓ : IsSelfAdjoint Γ)
    (ha : effectiveHamiltonian M Γ a = za • a) (ha1 : ‖a‖ = 1) :
    (⟪a, Γ a⟫_ℂ).re = decayWidth za := by
  have h := inner_decayOperator_eigenvector hM hΓ ha ha
  rw [inner_self_eq_norm_sq_to_K, ha1] at h
  rw [h, decayWidth]
  simp only [map_one, one_pow, mul_one, I_mul_re, sub_im, conj_im, sub_neg_eq_add]
  ring

/-- **Lee and Wolfenstein**: two unit eigenvectors of `M - iΓ/2` overlap by at most
`|⟨a, b⟩|² ≤ Γ_a Γ_b / ((m_a - m_b)² + ((Γ_a + Γ_b)/2)²)`. -/
theorem norm_inner_sq_mul_le (hM : IsSelfAdjoint M) (hΓ : Γ.IsPositive)
    (ha : effectiveHamiltonian M Γ a = za • a) (hb : effectiveHamiltonian M Γ b = zb • b)
    (ha1 : ‖a‖ = 1) (hb1 : ‖b‖ = 1) :
    ‖⟪a, b⟫_ℂ‖ ^ 2 * ((restEnergy za - restEnergy zb) ^ 2
        + ((decayWidth za + decayWidth zb) / 2) ^ 2)
      ≤ decayWidth za * decayWidth zb := by
  have h := norm_inner_apply_sq_le hΓ a b
  rw [decayWidth_eq_of_eigenvector hM hΓ.isSelfAdjoint ha ha1,
    decayWidth_eq_of_eigenvector hM hΓ.isSelfAdjoint hb hb1,
    inner_decayOperator_eigenvector hM hΓ.isSelfAdjoint ha hb] at h
  have e : ‖I * (zb - conj za)‖ ^ 2
      = (restEnergy za - restEnergy zb) ^ 2 + ((decayWidth za + decayWidth zb) / 2) ^ 2 := by
    rw [norm_mul, norm_I, one_mul, Complex.sq_norm, normSq_apply]
    simp only [sub_re, sub_im, conj_re, conj_im, sub_neg_eq_add, restEnergy, decayWidth]
    ring
  rwa [norm_mul, mul_pow, e, mul_comm] at h

end PhysicsMath.ParticlePhysics.NeutralMesons
