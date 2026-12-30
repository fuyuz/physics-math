module

public import PhysicsMath.CondensedMatter.OrbitalMagnetism.DiluteGas
public import PhysicsMath.CondensedMatter.OrbitalMagnetism.LevelPotential
public import PhysicsMath.CondensedMatter.QuantumHall.TorusLevels

/-!
# The levels of the magnetic statistics are those of the quantum mechanics

The partition function of `DiluteGas.lean` and the grand potential of `LevelPotential.lean` sum
over levels `ħω(n + ½)` with a given number of states per area. For a charged particle on a torus
with `N` quanta of flux (`QuantumHall/`) each of these energies has exactly `N` states, `qB/(2πħ)`
per area, and there are no other energies (`exists_torus_energy_eq`). This number is `g ħω` with
the density of states `g = m/(2πħ²)` of the plane without field.

## Physical assumptions
Those of `QuantumHall/`; no postulate is added.

## Main results
- `levelDegeneracy_eq`: `g ħω = qB/(2πħ)`
- `finrank_eigenspace_div_area`: the states per area of one level
- `landauPartition_eq_tsum_torus`, `orbitalPotential_eq_tsum_torus`
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.OrbitalMagnetism

open Real QuantumHall

variable (p : ChargedParticle) {L₁ L₂ θ₁ θ₂ : ℝ} {N : ℕ}

/-- The density of states `m/(2πħ²)` of the plane, for one spin state, times the distance `ħω` of
the levels is the number `qB/(2πħ)` of states per area of a level. -/
theorem levelDegeneracy_eq :
    p.mass / (2 * π * p.hbar ^ 2) * (p.hbar * p.cyclotronFreq)
      = p.charge * p.field / (2 * π * p.hbar) := by
  have := p.hbar_pos.ne'
  have := p.mass_pos.ne'
  rw [ChargedParticle.cyclotronFreq]
  field_simp

/-- **The states per area of one level** on a torus with `N` quanta of flux are `qB/(2πħ)`. -/
theorem finrank_eigenspace_div_area (h₁ : 0 < L₁) (h₂ : 0 < L₂)
    (hflux : L₁ * L₂ = 2 * π * N * p.magneticLength ^ 2) (n : ℕ) :
    (Module.finrank ℂ (Module.End.eigenspace (R := ℂ) (M := torusStates p L₁ L₂ θ₁ θ₂)
        (torusHamiltonian p L₁ L₂ θ₁ θ₂)
        ((p.hbar * p.cyclotronFreq * (n + 1 / 2) : ℝ) : ℂ)) : ℝ) / (L₁ * L₂)
      = p.charge * p.field / (2 * π * p.hbar) := by
  have hN : (N : ℝ) ≠ 0 := fun h => by
    rw [h, mul_zero, zero_mul] at hflux
    exact (mul_pos h₁ h₂).ne' hflux
  have hl : p.magneticLength ^ 2 = p.hbar / (p.charge * p.field) :=
    Real.sq_sqrt (div_pos p.hbar_pos p.charge_field_pos).le
  have := p.hbar_pos.ne'
  have := p.charge_field_pos.ne'
  rw [finrank_torusHamiltonian_eigenspace h₁ h₂ hflux n, hflux, hl]
  field_simp

/-- **The partition function of Landau levels** counts the states of the torus: the sum over the
levels of the Boltzmann factor times the states per area. -/
theorem landauPartition_eq_tsum_torus (h₁ : 0 < L₁) (h₂ : 0 < L₂)
    (hflux : L₁ * L₂ = 2 * π * N * p.magneticLength ^ 2) (T : ℝ) :
    landauPartition p.charge p.mass p.hbar T p.field
      = ∑' n : ℕ, (Module.finrank ℂ (Module.End.eigenspace (R := ℂ)
            (M := torusStates p L₁ L₂ θ₁ θ₂) (torusHamiltonian p L₁ L₂ θ₁ θ₂)
            ((p.hbar * p.cyclotronFreq * (n + 1 / 2) : ℝ) : ℂ)) : ℝ) / (L₁ * L₂)
          * exp (-(p.hbar * p.cyclotronFreq * (n + 1 / 2)) / T) := by
  simp only [finrank_eigenspace_div_area p h₁ h₂ hflux]
  rw [tsum_mul_left, landauPartition, ChargedParticle.cyclotronFreq]

/-- **The grand potential of the orbital motion** counts the states of the torus, twice for the
spin: `2g` states per area and energy without field give `2 qB/(2πħ)` per level. -/
theorem orbitalPotential_eq_tsum_torus (h₁ : 0 < L₁) (h₂ : 0 < L₂)
    (hflux : L₁ * L₂ = 2 * π * N * p.magneticLength ^ 2) (T μ : ℝ) :
    orbitalPotential (p.mass / (2 * π * p.hbar ^ 2)) T μ (p.hbar * p.cyclotronFreq)
      = -(2 * T) * ∑' n : ℕ, (Module.finrank ℂ (Module.End.eigenspace (R := ℂ)
            (M := torusStates p L₁ L₂ θ₁ θ₂) (torusHamiltonian p L₁ L₂ θ₁ θ₂)
            ((p.hbar * p.cyclotronFreq * (n + 1 / 2) : ℝ) : ℂ)) : ℝ) / (L₁ * L₂)
          * levelLog μ T (p.hbar * p.cyclotronFreq * (n + 1 / 2)) := by
  simp only [finrank_eigenspace_div_area p h₁ h₂ hflux, ← levelDegeneracy_eq p]
  rw [orbitalPotential, tsum_mul_left, tsum_mul_left]
  ring

end PhysicsMath.CondensedMatter.OrbitalMagnetism
