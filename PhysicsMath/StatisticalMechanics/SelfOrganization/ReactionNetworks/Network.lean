module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Chemical reaction networks

Species `s : σ` and reactions `r : ρ`. The reaction `r` turns the molecules of its **reactant
complex** into those of its **product complex**; a complex says how many molecules of every species
take part. A network is the description of a system, not a law of nature. How fast the reactions
run is said in `Postulates.lean`.

## Main definitions
- `Network`: reactant and product complexes and positive rate constants
- `Network.reactionVector`, `Network.stoichiometricSubspace`

## References
- M. Feinberg, *Foundations of Chemical Reaction Network Theory*, Springer (2019)
-/

@[expose] public section

namespace PhysicsMath.StatisticalMechanics.SelfOrganization

variable {σ ρ : Type*}

/-- A **reaction network**: for every reaction the two complexes and a rate constant. -/
structure Network (σ ρ : Type*) where
  /-- The number of molecules of each species that the reaction consumes. -/
  reactant : ρ → σ → ℕ
  /-- The number of molecules of each species that the reaction produces. -/
  product : ρ → σ → ℕ
  /-- The rate constant of the reaction. -/
  rate : ρ → ℝ
  /-- Rate constants are positive; a reaction that does not occur is left out. -/
  rate_pos : ∀ r, 0 < rate r

/-- The change of the numbers of molecules in one reaction. -/
def Network.reactionVector (N : Network σ ρ) (r : ρ) (s : σ) : ℝ :=
  (N.product r s : ℝ) - N.reactant r s

/-- The **stoichiometric subspace**: all combinations of the reaction vectors. The concentrations
can only change within it (`sub_mem_stoichiometricSubspace`). -/
def Network.stoichiometricSubspace (N : Network σ ρ) : Submodule ℝ (σ → ℝ) :=
  Submodule.span ℝ (Set.range N.reactionVector)

end PhysicsMath.StatisticalMechanics.SelfOrganization
