module

public import PhysicsMath.StatisticalMechanics.Canonical.Distribution
public import PhysicsMath.StatisticalMechanics.FluctuationTheorems.Basic

/-!
# Postulates of stochastic thermodynamics with discrete time

A system with finitely many microstates is in contact with a heat bath at inverse temperature `β`.
The assumptions about the dynamics are separate predicates, so that the type of each theorem shows
which of them it uses.

## Physical assumptions
- **Markov property**: the jump probabilities depend only on the present microstate. It is not a
  separate predicate: it is built into the trajectory probability `pathProb`, and every theorem
  about trajectories uses it.
- `IsStationary`: the canonical distribution is invariant under the jumps.
- `IsDetailedBalance`: microscopic reversibility, a stronger assumption than stationarity.
- `StartsInEquilibrium`: the initial microstate is canonically distributed.

Each is satisfiable: see `Examples/Metropolis.lean`. `Examples/Cycle.lean` shows that stationarity
does not imply detailed balance.

Not covered: continuous time and continuous state spaces, strong coupling to the bath, and quantum
systems.

## References
- C. Jarzynski, *Nonequilibrium equality for free energy differences*, Phys. Rev. Lett. **78**,
  2690 (1997)
- G. E. Crooks, *Entropy production fluctuation theorem and the nonequilibrium work relation for
  free energy differences*, Phys. Rev. E **60**, 2721 (1999)
-/

@[expose] public section

namespace PhysicsMath.StatisticalMechanics.FluctuationTheorems

open Canonical

variable {ι : Type*} [Fintype ι]

/-- **Equilibrium is stationary**: the canonical distribution of the energy `E` at `β` is invariant
under the jumps with matrix `M`. -/
def IsStationary (E : ι → ℝ) (β : ℝ) (M : ι → ι → ℝ) : Prop :=
  ∀ y, ∑ x, canonical E β x * M x y = canonical E β y

/-- **Detailed balance** (microscopic reversibility): in equilibrium, the jumps `x → y` are as
frequent as the jumps `y → x`. -/
def IsDetailedBalance (E : ι → ℝ) (β : ℝ) (M : ι → ι → ℝ) : Prop :=
  ∀ x y, canonical E β x * M x y = canonical E β y * M y x

/-- **Initial equilibrium**: the initial distribution `p` is the canonical distribution of `E` at
`β`. -/
def StartsInEquilibrium (E : ι → ℝ) (β : ℝ) (p : ι → ℝ) : Prop :=
  p = canonical E β

end PhysicsMath.StatisticalMechanics.FluctuationTheorems
