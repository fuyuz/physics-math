module

public import PhysicsMath.Mathematics.RandomPhases
public import PhysicsMath.Optics.SmallParticles.Scattering

/-!
# Scattering by a dilute gas

For particles at random places the scattered intensities add. A gas of `N` particles per volume
therefore weakens a beam with the coefficient `Nσ = ω⁴(n² - 1)²/(6πN)`, where `n` is its index of
refraction: from the index of air and the weakening of sunlight follows the number of molecules.

## Physical assumptions
- **Independent scatterers**: the particles are at independent random places, so that the phases of
  their fields in a direction away from the beam are independent and uniformly distributed.
  Multiple scattering is neglected.
- **A dilute gas**: `n² - 1 = Nα` with the real polarizability `α` of one particle.
- Each particle is a small dipole (`Scattering.lean`).

## Main results
- `mean_normSq_random_phases`: the mean power of `N` scatterers is `N` times that of one
- `attenuation_eq`: `Nσ = ω⁴(n² - 1)²/(6πN)`
- `particle_density`: `N = ω⁴(n² - 1)²/(6πβ)` from the attenuation `β`

## References
- Lord Rayleigh, *On the transmission of light through an atmosphere containing small particles in
  suspension, and on the origin of the blue of the sky*, Phil. Mag. **47**, 375 (1899)
-/

@[expose] public section

open MeasureTheory Complex Matrix PhysicsMath.Mathematics
open scoped Real

namespace PhysicsMath.Optics.SmallParticles

/-- **Intensities add**: if the fields `e^{iφ_j} q` of the particles have independent uniform
phases, the mean of `|∑_j e^{iφ_j} q|²` is the number of particles times `|q|²`. With
`q = n × p` this is the angular distribution of `average_angularPower_oscillating`. -/
theorem mean_normSq_random_phases (ι : Type*) [Fintype ι] (q : Fin 3 → ℂ) :
    ∫ φ : ι → ℝ, ∑ i, normSq (((∑ j, cexp (I * φ j)) • q) i)
        ∂(Measure.pi fun _ : ι => uniformPhase)
      = Fintype.card ι * ∑ i, normSq (q i) := by
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, ← Finset.mul_sum]
  rw [integral_mul_const, integral_normSq_sum_exp]

/-- The attenuation coefficient `Nσ` of `N` independent particles per volume. -/
noncomputable def attenuation (N : ℝ) (α : ℂ) (ω : ℝ) : ℝ :=
  N * crossSection α ω

/-- **The attenuation of a dilute gas** with the index `n² = 1 + Nα`:
`Nσ = ω⁴(n² - 1)²/(6πN)`. -/
theorem attenuation_eq {N α n ω : ℝ} (hN : N ≠ 0) (hn : n ^ 2 - 1 = N * α) :
    attenuation N α ω = ω ^ 4 * (n ^ 2 - 1) ^ 2 / (6 * π * N) := by
  rw [attenuation, crossSection, normSq_ofReal, hn]
  field_simp

/-- **Counting molecules**: the number per volume follows from the index of refraction `n` and the
attenuation coefficient `β`, `N = ω⁴(n² - 1)²/(6πβ)`. -/
theorem particle_density {N α n ω β : ℝ} (hN : N ≠ 0) (hn : n ^ 2 - 1 = N * α)
    (hβ : attenuation N α ω = β) (hβ0 : β ≠ 0) :
    N = ω ^ 4 * (n ^ 2 - 1) ^ 2 / (6 * π * β) := by
  rw [attenuation_eq hN hn] at hβ
  have h : ω ^ 4 * (n ^ 2 - 1) ^ 2 = β * (6 * π * N) :=
    (div_eq_iff (mul_ne_zero (by positivity) hN)).1 hβ
  rw [h]
  field_simp

end PhysicsMath.Optics.SmallParticles
