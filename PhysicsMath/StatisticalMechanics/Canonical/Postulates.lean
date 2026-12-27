module

public import PhysicsMath.StatisticalMechanics.Canonical.Basic

/-!
# Postulate: the principle of maximum entropy

This is the only physical postulate of the canonical ensemble: an equilibrium state with a given
mean energy has the largest entropy among all probability distributions with that mean energy.

## Physical assumptions
- The principle of maximum entropy, stated as `IsEquilibrium`.

The postulate does not assert that an equilibrium state exists, and it does not mention a
temperature. Existence is proved in `Gibbs.lean` and `Temperature.lean`.

## References
- E. T. Jaynes, *Information Theory and Statistical Mechanics*, Phys. Rev. **106**, 620 (1957)
-/

@[expose] public section

namespace PhysicsMath.StatisticalMechanics.Canonical

variable {ι : Type*} [Fintype ι]

/-- **Principle of maximum entropy**: `p` is an equilibrium state of the system with energy function
`E` at mean energy `U`. That is, `p` is a probability distribution with mean energy `U`, and no
probability distribution with mean energy `U` has a larger entropy. -/
structure IsEquilibrium (E : ι → ℝ) (U : ℝ) (p : ι → ℝ) : Prop where
  isDistribution : IsDistribution p
  meanEnergy_eq : meanEnergy E p = U
  entropy_le : ∀ q, IsDistribution q → meanEnergy E q = U → entropy q ≤ entropy p

end PhysicsMath.StatisticalMechanics.Canonical
