module

public import PhysicsMath.Mathematics.EigenprojectionFamily
public import PhysicsMath.QuantumMechanics.AdiabaticTheorem.Basic

/-!
# The adiabatic theorem in finite dimension, from the Hamiltonian alone

In finite dimension nothing has to be assumed about the projections onto the level: if `K s` is
twice continuously differentiable, `E s` is a continuous function with values in the spectrum of
`K s`, and the other eigenvalues keep the distance `g` from `E s`, then the eigenprojections are
twice continuously differentiable and `E` is continuously differentiable. The level may have any
multiplicity.

## Physical assumptions
The von Neumann equation with a time-dependent Hamiltonian,
`LinearResponse.IsVonNeumannEvolution`; its unitary propagator is used here.

## Main results
- `isGappedLevel_eigenspace`: a continuous eigenvalue separated by a gap is a level in the sense
  of `IsGappedLevel`
- `exists_norm_leakage_eigenspace_le`: the adiabatic theorem for it

## References
- M. Born, V. Fock, *Beweis des Adiabatensatzes*, Z. Phys. **51**, 165 (1928)
- T. Kato, *On the adiabatic theorem of quantum mechanics*, J. Phys. Soc. Jpn. **5**, 435 (1950)
-/

@[expose] public section

open Set Module.End

namespace PhysicsMath.QuantumMechanics.AdiabaticTheorem

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.StatisticalMechanics.LinearResponse
open PhysicsMath.Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable {K : ℝ → Observable H} {E : ℝ → ℝ} {g : ℝ}

/-- **The level of a gapped eigenvalue**: the hypotheses on the projections follow from those on
the Hamiltonian and the eigenvalue. -/
theorem isGappedLevel_eigenspace (hK : ContDiff ℝ 2 fun s => (K s : H →L[ℂ] H))
    (hE : Continuous E) (hg : 0 < g)
    (hev : ∀ s, HasEigenvalue ((K s : H →L[ℂ] H) : H →ₗ[ℂ] H) (E s))
    (hgap : ∀ s, ∀ μ : ℝ, HasEigenvalue ((K s : H →L[ℂ] H) : H →ₗ[ℂ] H) μ → μ ≠ E s →
      g ≤ |μ - E s|) :
    IsGappedLevel K E
      (fun s => (eigenspace ((K s : H →L[ℂ] H) : H →ₗ[ℂ] H) (E s)).starProjection) g where
  contDiff_K := hK.of_le one_le_two
  contDiff_E := (contDiff_eigenvalue_of_gap (fun s => (K s).2) hK hE hg hev hgap).of_le
    one_le_two
  contDiff_P := contDiff_starProjection_eigenspace (fun s => (K s).2) hK hE hg hgap
  gapped s := isGappedProjection_eigenspace (K s).2 hg (hgap s)

/-- **The adiabatic theorem in finite dimension**: a state that starts in the eigenspace of a
gapped eigenvalue `E 0` is found outside the eigenspace of `E (t / T)` with an amplitude of at
most `C ħ / T`. -/
theorem exists_norm_leakage_eigenspace_le (hK : ContDiff ℝ 2 fun s => (K s : H →L[ℂ] H))
    (hE : Continuous E) (hg : 0 < g)
    (hev : ∀ s, HasEigenvalue ((K s : H →L[ℂ] H) : H →ₗ[ℂ] H) (E s))
    (hgap : ∀ s, ∀ μ : ℝ, HasEigenvalue ((K s : H →L[ℂ] H) : H →ₗ[ℂ] H) μ → μ ≠ E s →
      g ≤ |μ - E s|) :
    ∃ C, 0 ≤ C ∧ ∀ ħ T : ℝ, 0 < ħ → 0 < T → ∀ t ∈ Icc 0 T, ∀ ψ₀ : H,
      (K 0 : H →L[ℂ] H) ψ₀ = (E 0 : ℂ) • ψ₀ →
      ‖(1 - (eigenspace ((K (t / T) : H →L[ℂ] H) : H →ₗ[ℂ] H) (E (t / T))).starProjection)
        (propagator ħ (slowHamiltonian K T) t ψ₀)‖ ≤ C * ħ / T * ‖ψ₀‖ := by
  obtain ⟨C, hC0, hC⟩ :=
    (isGappedLevel_eigenspace hK hE hg hev hgap).exists_norm_leakage_apply_le
  refine ⟨C, hC0, fun ħ T hħ hT t ht ψ₀ hψ₀ => hC ħ T hħ hT t ht ψ₀ ?_⟩
  exact Submodule.starProjection_eq_self_iff.mpr (mem_eigenspace_iff.mpr hψ₀)

end PhysicsMath.QuantumMechanics.AdiabaticTheorem
