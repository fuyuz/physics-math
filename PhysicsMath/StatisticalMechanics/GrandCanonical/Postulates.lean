module

public import PhysicsMath.StatisticalMechanics.GrandCanonical.Density

/-!
# Postulate: the principle of maximum entropy for infinitely many microstates

`Canonical.IsEquilibrium` states the principle of maximum entropy for finitely many microstates.
Bosons and classical particles have infinitely many. The statement below is the same principle for
densities with respect to a reference measure. It cannot be deduced from the finite case: it says
which states of an infinite system are equilibrium states. For the counting measure on finitely
many microstates it agrees with `Canonical.IsEquilibrium` (`isEquilibrium_count_iff`).

## Physical assumptions
- The principle of maximum entropy, stated as `IsEquilibrium`.

The postulate does not assert that an equilibrium state exists, and it does not mention a
temperature. It compares states with finite mean energy and finite entropy only (`IsState`).

## References
- E. T. Jaynes, *Information Theory and Statistical Mechanics*, Phys. Rev. **106**, 620 (1957)
-/

@[expose] public section

open MeasureTheory

namespace PhysicsMath.StatisticalMechanics.GrandCanonical

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Principle of maximum entropy**: `ρ` is an equilibrium state of the system with reference
measure `m` and energy `H` at mean energy `U`. That is, `ρ` is a state with mean energy `U`, and no
state with mean energy `U` has a larger entropy. -/
structure IsEquilibrium (m : Measure Ω) (H : Ω → ℝ) (U : ℝ) (ρ : Ω → ℝ) : Prop where
  isState : IsState m H ρ
  meanEnergy_eq : expectation m ρ H = U
  entropy_le : ∀ σ, IsState m H σ → expectation m σ H = U → stateEntropy m σ ≤ stateEntropy m ρ

end PhysicsMath.StatisticalMechanics.GrandCanonical
