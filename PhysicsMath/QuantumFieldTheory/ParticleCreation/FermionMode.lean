module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import PhysicsMath.QuantumFieldTheory.FermionicFock.ParticleAntiparticle
public import PhysicsMath.QuantumFieldTheory.FermionicFock.ScalarField

/-!
# A mode of a fermion field in an external field

For fermions a mode is a state of the one-particle equation `i ψ' = H(t) ψ` with a Hermitian
`H(t)`; for a given momentum and spin it has two levels, of positive and of negative energy. The
evolution is unitary, so the amplitudes obey `|α|² + |β|² = 1`, in contrast to `|α|² - |β|² = 1`
for bosons (`Modes.lean`): there is at most one pair in every mode. In the Fock space of particles
and antiparticles, the mean number of particles in the mode `g` after the evolution is the weight
of the negative energies in `g` evolved back.

## Physical assumptions
The quantization of the free fermion field of the library (`ParticleAntiparticle.lean`); the
external field is given and not changed by the particles (an input). Units `ħ = c = 1`.

## Main results
- `norm_eq_of_isSelfAdjoint`: the norm of a mode is constant
- `occupation_add_occupation`: `|α|² + |β|² = 1`, so at most one pair in every mode
- `norm_sq_field_fockVacuum`: the number of particles that the vacuum contains after an evolution

## Not covered
The field with infinitely many modes and its vacuum after the external field is switched off.

## References
- L. Parker, *Quantized Fields and Particle Creation in Expanding Universes. I*, Phys. Rev. 183,
  1057 (1969)
-/

@[expose] public section

open Complex PhysicsMath.QuantumFieldTheory.FermionicFock
open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.QuantumFieldTheory.ParticleCreation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **The norm of a mode is constant**: `i ψ' = H(t) ψ` with self-adjoint `H(t)`. -/
theorem norm_eq_of_isSelfAdjoint {H : ℝ → E →L[ℂ] E} (hH : ∀ t, IsSelfAdjoint (H t))
    {ψ : ℝ → E} (hψ : ∀ t, HasDerivAt ψ (-I • H t (ψ t)) t) (s t : ℝ) : ‖ψ s‖ = ‖ψ t‖ := by
  have h : ∀ t, HasDerivAt (fun t => ⟪ψ t, ψ t⟫_ℂ) 0 t := fun t => by
    refine ((hψ t).inner ℂ (hψ t)).congr_deriv ?_
    have hsym : ⟪H t (ψ t), ψ t⟫_ℂ = ⟪ψ t, H t (ψ t)⟫_ℂ := (hH t).isSymmetric _ _
    rw [inner_smul_right, inner_smul_left, hsym, map_neg, conj_I]
    ring
  have hc := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) s t
  simp only [inner_self_eq_norm_sq_to_K] at hc
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (ofReal_injective
    (by push_cast; exact hc))

/-- **At most one pair in every mode**: for two levels with any orthonormal states, for instance of
positive and negative energy at the time `t`, the two probabilities add up to one. -/
theorem occupation_add_occupation {H : ℝ → E →L[ℂ] E} (hH : ∀ t, IsSelfAdjoint (H t))
    {ψ : ℝ → E} (hψ : ∀ t, HasDerivAt ψ (-I • H t (ψ t)) t) (h0 : ‖ψ 0‖ = 1)
    (b : OrthonormalBasis (Fin 2) ℂ E) (t : ℝ) :
    ‖⟪b 0, ψ t⟫_ℂ‖ ^ 2 + ‖⟪b 1, ψ t⟫_ℂ‖ ^ 2 = 1 := by
  rw [← Fin.sum_univ_two (fun i => ‖⟪b i, ψ t⟫_ℂ‖ ^ 2), b.sum_sq_norm_inner_right,
    norm_eq_of_isSelfAdjoint hH hψ t 0, h0, one_pow]

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  (κ : L ≃ₗᵢ⋆[ℂ] L) (M : Submodule ℂ L) [M.HasOrthogonalProjection]

/-- **The particles that the vacuum contains**: `‖Ψ(f) Ω‖² = ‖(1 - P) f‖²`. With `f = V† g` for
the evolution `V` of one particle and a state `g` of positive energy, this is the mean number of
particles in the state `g` at late times: the probability that a state of negative energy has
evolved into `g`. It is at most `‖g‖²`. -/
theorem norm_sq_field_fockVacuum (f : L) :
    ‖field κ M f (fockVacuum (ParticleSpace κ M))‖ ^ 2 = ‖Mᗮ.starProjection f‖ ^ 2 := by
  have h : field κ M f (fockVacuum (ParticleSpace κ M))
      = create (antiPart κ M f) (fockVacuum (ParticleSpace κ M)) := by
    rw [field, _root_.add_apply, annihilate_fockVacuum, zero_add, star_annihilate]
  rw [h, norm_create_fockVacuum, @norm_sq_eq_re_inner ℂ, inner_antiPart,
    @norm_sq_eq_re_inner ℂ,
    Mᗮ.inner_starProjection_left_eq_right f (Mᗮ.starProjection f),
    Mᗮ.starProjection_eq_self_iff.2 (Mᗮ.starProjection_apply_mem f)]

end PhysicsMath.QuantumFieldTheory.ParticleCreation
