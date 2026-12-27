module

public import PhysicsMath.StatisticalMechanics.IdealGases.Fermions

/-!
# Example: two levels and fermions

Two one-particle states with energies `0` and `ε`, at chemical potential `ε/2`: on average there is
one particle, at every temperature.

## Main results
- `meanNumber_half_filling`: `⟨N⟩ = 1`
-/

@[expose] public section

open Real PhysicsMath.StatisticalMechanics.Canonical
  PhysicsMath.StatisticalMechanics.GrandCanonical

namespace PhysicsMath.StatisticalMechanics.IdealGases.Examples

/-- At the chemical potential `ε/2` two levels `0` and `ε` hold one fermion on average. -/
theorem meanNumber_half_filling (ε β : ℝ) :
    meanEnergy fermionNumber (grandCanonical (fermionEnergy ![0, ε]) fermionNumber β (ε / 2))
      = 1 := by
  rw [meanNumber_fermion, Fin.sum_univ_two, fermiOccupation, fermiOccupation]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have h1 : β * (0 - ε / 2) = -(β * ε / 2) := by ring
  have h2 : β * (ε - ε / 2) = β * ε / 2 := by ring
  rw [h1, h2, exp_neg]
  have := exp_pos (β * ε / 2)
  field_simp
  ring

end PhysicsMath.StatisticalMechanics.IdealGases.Examples
