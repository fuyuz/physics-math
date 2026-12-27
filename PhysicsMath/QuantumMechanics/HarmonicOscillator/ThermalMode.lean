module

public import PhysicsMath.QuantumMechanics.HarmonicOscillator.Eigenfunctions
public import PhysicsMath.StatisticalMechanics.IdealGases.HarmonicMode

/-!
# The energy levels of a harmonic mode

`StatisticalMechanics/IdealGases/HarmonicMode.lean` takes the energies `n ħω` of a mode as an
input. They are the energies of the harmonic oscillator of the same frequency, counted from the
ground state: the zero-point energy `ħω/2` is left out there.

## Main results
- `energy_sub_energy_zero`: `Eₙ - E₀ = n ħω`, the energy of the mode with `n` quanta
-/

@[expose] public section

namespace PhysicsMath.QuantumMechanics.HarmonicOscillator

open StatisticalMechanics.IdealGases

/-- The energy of the `n`-th stationary state above the ground state is the energy of `n` quanta
`ħω` used in the statistical mechanics of a harmonic mode. -/
theorem energy_sub_energy_zero (o : Oscillator) (n : ℕ) :
    energy o n - energy o 0
      = bosonEnergy (fun _ : Unit => o.hbar * o.freq) (fun _ => n) := by
  simp only [energy, bosonEnergy, Finset.univ_unique, Finset.sum_singleton, Nat.cast_zero]
  ring

end PhysicsMath.QuantumMechanics.HarmonicOscillator
