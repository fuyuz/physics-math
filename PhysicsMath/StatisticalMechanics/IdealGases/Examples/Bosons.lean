module

public import PhysicsMath.StatisticalMechanics.IdealGases.Bosons

/-!
# Example: bosons in two one-particle states

Two one-particle states with energies `1` and `2` at chemical potential `0` and `β = 1`. The
conditions of the theorems are satisfiable, and the grand canonical distribution is an equilibrium
state.
-/

@[expose] public section

open Real MeasureTheory PhysicsMath.StatisticalMechanics.GrandCanonical

namespace PhysicsMath.StatisticalMechanics.IdealGases.Examples

/-- The two levels satisfy the assumptions of the principle of maximum entropy. -/
theorem isEquilibrium_two_levels :
    ∃ U, IsEquilibrium Measure.count (grandEnergy (bosonEnergy ![1, 2]) bosonNumber 0) U
      (boseDistribution ![1, 2] 1 0) :=
  ⟨_, isEquilibrium_boson one_pos fun k => by fin_cases k <;> norm_num⟩

end PhysicsMath.StatisticalMechanics.IdealGases.Examples
