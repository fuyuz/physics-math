module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Logic.Relation
public import PhysicsMath.Mathematics.PoissonAverage
public import PhysicsMath.StatisticalMechanics.FluctuationTheorems.Basic

/-!
# Postulates of stochastic thermodynamics with continuous time

A system has finitely many microstates `i : ι` and jumps at random times. `r i j` is the rate of the
jumps from `i` to `j`, and `p t i` the probability to be in `i` at the time `t`. The values `r i i`
have no meaning and are never used.

## Physical assumptions
- **The system is a Markov jump process** (`IsRateMatrix`, `counterExpectation`): in a short time
  `dt` it jumps from `i` to `j` with probability `r i j dt`, with `r i j ≥ 0`, and depends on
  nothing earlier. For rates that do not depend on time the assumption is the probability of the
  trajectories: the jumps happen at ticks of a Poisson clock of rate `Λ`, with the transition
  matrix `1 + K/Λ`. `counterExpectation` is defined by this description, and whoever applies the
  results to a system assumes it. The master equation and the equations for the moments of a
  counted current follow from it (`CurrentMoments.lean`).
- **The master equation for rates that depend on time** (`SolvesMasterEquation`):
  `p' i = ∑ j, (p j r j i - p i r i j)`. It is assumed: trajectories with time-dependent rates are
  not defined here.

Two further predicates restrict the rates. They are not needed for the dynamics:
- `IsReversible`: a jump is possible exactly if the reverse jump is. Needed for a finite entropy
  production.
- `IsLocalDetailedBalance`: `log (r i j / r j i) = β (E i - E j + w i j)`. It is needed only to
  read the entropy given to the environment as heat. `w i j` is the work of a force that does not
  come from the energy.

Satisfiability: see `Examples/Ring.lean`, and `MasterEquation.exists_solution` for the dynamics.

Not covered: continuous state spaces, strong coupling to the bath, quantum systems.

## References
- J. Schnakenberg, *Network theory of microscopic and macroscopic behavior of master equation
  systems*, Rev. Mod. Phys. **48**, 571 (1976)
- U. Seifert, *Stochastic thermodynamics, fluctuation theorems and molecular machines*,
  Rep. Prog. Phys. **75**, 126001 (2012)
-/

@[expose] public section

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics

open FluctuationTheorems Mathematics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The probability flux `p i r i j` of the jumps from `i` to `j`; it is `0` for `i = j`. -/
def flux (r : ι → ι → ℝ) (p : ι → ℝ) (i j : ι) : ℝ := if i = j then 0 else p i * r i j

/-- The right-hand side `∑ j, (p j r j i - p i r i j)` of the master equation: gain minus loss. -/
def masterRHS (r : ι → ι → ℝ) (p : ι → ℝ) (i : ι) : ℝ := ∑ j, (flux r p j i - flux r p i j)

/-- The rates of the jumps between different microstates are nonnegative. -/
def IsRateMatrix (r : ι → ι → ℝ) : Prop := ∀ i j, i ≠ j → 0 ≤ r i j

/-- **The master equation** on the set of times `s`, with rates that may depend on time. -/
def SolvesMasterEquation (r : ℝ → ι → ι → ℝ) (p : ℝ → ι → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, ∀ i, HasDerivWithinAt (fun u => p u i) (masterRHS (r t) (p t) i) s t

/-- A jump is possible exactly if the reverse jump is. -/
def IsReversible (r : ι → ι → ℝ) : Prop := ∀ i j, i ≠ j → (0 < r i j ↔ 0 < r j i)

/-- **Local detailed balance**: `log (r i j / r j i) = β (E i - E j + w i j)` for every possible
jump. -/
def IsLocalDetailedBalance (β : ℝ) (E : ι → ℝ) (w r : ι → ι → ℝ) : Prop :=
  ∀ i j, i ≠ j → 0 < r i j → Real.log (r i j / r j i) = β * (E i - E j + w i j)

/-- Every microstate can be reached from every other one by possible jumps. -/
def IsIrreducible (r : ι → ι → ℝ) : Prop :=
  ∀ i j, Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < r a b) i j

/-- `p` is a stationary solution of the master equation. -/
def IsStationaryDistribution (r : ι → ι → ℝ) (p : ι → ℝ) : Prop := ∀ i, masterRHS r p i = 0

/-! ### Trajectories

A route to the probability of trajectories that needs no measure on a space of paths: let `Λ > 0`
be at least as large as every exit rate. A clock ticks at the times of a Poisson process of rate
`Λ`, and at every tick the system jumps with the transition matrix `1 + K/Λ`, where `K` is the
matrix of the master equation; it may also stay where it is. -/

/-- The jump probabilities of one tick of the clock of rate `Λ`: `r i j / Λ` to another microstate
`j`, and the rest to stay. -/
noncomputable def stepMatrix (r : ι → ι → ℝ) (Λ : ℝ) (i j : ι) : ℝ :=
  if i = j then 1 - (∑ k, if i = k then 0 else r i k) / Λ else r i j / Λ

/-- `Λ` is a possible rate of the clock: positive and at least as large as every exit rate. -/
def IsClockRate (r : ι → ι → ℝ) (Λ : ℝ) : Prop :=
  0 < Λ ∧ ∀ i, ∑ k, (if i = k then 0 else r i k) ≤ Λ

/-- The counter after the trajectory `x`: every jump `i → j` to another microstate adds `d i j`. -/
def jumpCount {M : Type*} [AddCommMonoid M] (d : ι → ι → M) {n : ℕ} (x : Fin (n + 1) → ι) : M :=
  ∑ k : Fin n, if x k.castSucc = x k.succ then 0 else d (x k.castSucc) (x k.succ)

/-- `E[g(J) 1_{X = i}]` after `n` ticks of the clock: the sum over all trajectories of `n` steps
that start with the distribution `p` and end in `i`. -/
noncomputable def stepExpectation {M : Type*} [AddCommMonoid M] (r : ι → ι → ℝ) (Λ : ℝ)
    (d : ι → ι → M) (p : ι → ℝ) (g : M → ℝ) (n : ℕ) (i : ι) : ℝ :=
  ∑ x : Fin (n + 1) → ι, if x (Fin.last n) = i then
    pathProb p (fun _ => stepMatrix r Λ) x * g (jumpCount d x) else 0

/-- **The expectation value `E[g(J_t) 1_{X_t = i}]` of the jump process** that starts with the
distribution `p`, where `J_t` counts the jumps with the increments `d`: the number of ticks up to
the time `t` has a Poisson distribution of mean `Λ t`. It does not depend on `Λ`
(`counterExpectation_eq_of_clock`). -/
noncomputable def counterExpectation {M : Type*} [AddCommMonoid M] (r : ι → ι → ℝ) (Λ : ℝ)
    (d : ι → ι → M) (p : ι → ℝ) (g : M → ℝ) (t : ℝ) (i : ι) : ℝ :=
  poissonAverage (fun n => stepExpectation r Λ d p g n i) (Λ * t)

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics
