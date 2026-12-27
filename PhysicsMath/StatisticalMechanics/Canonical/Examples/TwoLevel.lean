module

public import PhysicsMath.StatisticalMechanics.Canonical.Temperature

/-!
# Example: two-level system

Two microstates with energies `0` and `ε`.

## Main results
- `partitionFunction_energy`: `Z = 1 + exp (-β ε)`
- `meanEnergy_eq`: `U = ε exp (-β ε) / (1 + exp (-β ε))`
- `isEquilibrium`: the postulate is satisfied
- `beta_pos_iff_lt_half`: for `ε > 0`, `β > 0` exactly if `U < ε/2`
-/

@[expose] public section

open Real

namespace PhysicsMath.StatisticalMechanics.Canonical.Examples.TwoLevel

/-- The energies of the two microstates: `0` and `ε`. -/
def energy (ε : ℝ) : Fin 2 → ℝ :=
  ![0, ε]

/-- `Z = 1 + exp (-β ε)`. -/
theorem partitionFunction_energy (ε β : ℝ) :
    partitionFunction (energy ε) β = 1 + exp (-β * ε) := by
  simp [partitionFunction, energy, Fin.sum_univ_two]

/-- `U = ε exp (-β ε) / (1 + exp (-β ε))`. -/
theorem meanEnergy_eq (ε β : ℝ) :
    meanEnergy (energy ε) (canonical (energy ε) β)
      = ε * exp (-β * ε) / (1 + exp (-β * ε)) := by
  rw [meanEnergy_canonical, partitionFunction_energy]
  simp [energy, Fin.sum_univ_two, mul_comm]

/-- The canonical distribution of the two-level system is an equilibrium state, so the postulate is
satisfiable. -/
theorem isEquilibrium (ε β : ℝ) :
    IsEquilibrium (energy ε) (ε * exp (-β * ε) / (1 + exp (-β * ε)))
      (canonical (energy ε) β) := by
  rw [← meanEnergy_eq]
  exact isEquilibrium_canonical _ _

/-- For `ε > 0` the temperature is positive exactly if the mean energy is below `ε/2`. Larger mean
energies (population inversion) need `β < 0`. -/
theorem beta_pos_iff_lt_half {ε : ℝ} (hε : 0 < ε) (β : ℝ) :
    0 < β ↔ meanEnergy (energy ε) (canonical (energy ε) β) < ε / 2 := by
  have h₀ : meanEnergy (energy ε) (canonical (energy ε) 0) = ε / 2 := by
    rw [meanEnergy_eq, neg_zero, zero_mul, exp_zero, mul_one, one_add_one_eq_two]
  rw [← h₀]
  exact beta_pos_iff ⟨0, 1, by simpa [energy] using hε.ne⟩ β

end PhysicsMath.StatisticalMechanics.Canonical.Examples.TwoLevel
