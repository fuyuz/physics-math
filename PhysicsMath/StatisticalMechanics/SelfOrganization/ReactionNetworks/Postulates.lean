module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PhysicsMath.StatisticalMechanics.SelfOrganization.ReactionNetworks.Network

/-!
# Postulate of chemical kinetics: the law of mass action

`c t s` is the concentration of the species `s` at the time `t`.

## Physical assumption
- **The law of mass action** (`ObeysMassAction`): a reaction runs at a rate equal to its rate
  constant times the product of the concentrations of its reactants, one factor for every molecule
  consumed, and the concentrations change by the reaction vectors at these rates.

It is meant for a well stirred, dilute mixture at a constant temperature and volume, in which the
reactions are elementary steps. Substances that are fed in or removed at a fixed rate are described
by reactions with an empty reactant or product complex, and substances held at a fixed
concentration are absorbed into the rate constants.

For networks with a conserved mass this law is a theorem about the jump process that counts the
molecules, in the limit of a large volume, if every choice of the reacting molecules is equally
likely (`PopulationProcesses/Kurtz.lean`). It remains an assumption for the other networks, among
them those with a supply of molecules. For fluctuations see `PopulationProcesses/`.

Not covered: space (see `Patterns/`), rate laws of effective reactions such as those of enzymes, and
concentrated mixtures.

Satisfiability: `Examples/Isomerization.lean`, and `exists_obeysMassAction_of_complexBalanced`.

## References
- F. Horn, R. Jackson, *General mass action kinetics*, Arch. Ration. Mech. Anal. **47**, 81 (1972)
-/

@[expose] public section

open Set

namespace PhysicsMath.StatisticalMechanics.SelfOrganization

variable {σ ρ : Type*} [Fintype σ] [Fintype ρ]

/-- The rate `k ∏ c_s^{y_s}` of the reaction `r` by mass action. -/
def Network.massActionRate (N : Network σ ρ) (c : σ → ℝ) (r : ρ) : ℝ :=
  N.rate r * ∏ s, c s ^ N.reactant r s

/-- The rate of change `∑ r, v_r(c) (y'_r - y_r)` of the concentrations by mass action. -/
def Network.massActionField (N : Network σ ρ) (c : σ → ℝ) (s : σ) : ℝ :=
  ∑ r, N.massActionRate c r * N.reactionVector r s

/-- **The law of mass action**: for all times `t ≥ 0` the concentrations change at the rate
`N.massActionField`. -/
def Network.ObeysMassAction (N : Network σ ρ) (c : ℝ → σ → ℝ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt c (N.massActionField (c t)) (Ici 0) t

end PhysicsMath.StatisticalMechanics.SelfOrganization
