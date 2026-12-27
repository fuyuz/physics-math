module

public import PhysicsMath.StatisticalMechanics.GrandCanonical.Basic

/-!
# Example: an adsorption site

A site that is either empty or holds one particle of energy `ε`, in contact with a gas of particles
at chemical potential `μ`.

## Main results
- `grandPartitionFunction_site`: `Ξ = 1 + exp (-β (ε - μ))`
- `meanNumber_site`: the probability that the site is occupied is `1/(exp (β (ε - μ)) + 1)`
  (the Langmuir isotherm)
-/

@[expose] public section

open Real PhysicsMath.StatisticalMechanics.Canonical

namespace PhysicsMath.StatisticalMechanics.GrandCanonical.Examples.SingleSite

/-- The energies of the empty and of the occupied site. -/
def energy (ε : ℝ) : Fin 2 → ℝ :=
  ![0, ε]

/-- The particle numbers of the empty and of the occupied site. -/
def number : Fin 2 → ℝ :=
  ![0, 1]

/-- `Ξ = 1 + exp (-β (ε - μ))`. -/
theorem grandPartitionFunction_site (ε β μ : ℝ) :
    grandPartitionFunction (energy ε) number β μ = 1 + exp (-β * (ε - μ)) := by
  simp [grandPartitionFunction, partitionFunction, grandEnergy, energy, number, Fin.sum_univ_two]

/-- The mean particle number of the site is `1/(exp (β (ε - μ)) + 1)`. -/
theorem meanNumber_site (ε β μ : ℝ) :
    meanEnergy number (grandCanonical (energy ε) number β μ) = 1 / (exp (β * (ε - μ)) + 1) := by
  have h : meanEnergy number (grandCanonical (energy ε) number β μ)
      = exp (-β * (ε - μ)) / (1 + exp (-β * (ε - μ))) := by
    rw [← grandPartitionFunction_site]
    simp [meanEnergy, grandCanonical, canonical, grandPartitionFunction, grandEnergy, energy,
      number, Fin.sum_univ_two]
  rw [h, neg_mul, exp_neg]
  have := exp_pos (β * (ε - μ))
  field_simp

end PhysicsMath.StatisticalMechanics.GrandCanonical.Examples.SingleSite
