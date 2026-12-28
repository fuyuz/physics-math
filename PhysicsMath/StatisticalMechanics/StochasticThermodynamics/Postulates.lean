module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Logic.Relation

/-!
# Postulates of stochastic thermodynamics with continuous time

A system has finitely many microstates `i : ι` and jumps at random times. `r i j` is the rate of the
jumps from `i` to `j`, and `p t i` the probability to be in `i` at the time `t`. The values `r i i`
have no meaning and are never used.

## Physical assumptions
- **Markovian dynamics** (`IsRateMatrix`, `SolvesMasterEquation`): the probability to jump from `i`
  to `j` in a short time `dt` is `r i j dt`, with `r i j ≥ 0`, and depends on nothing earlier. Hence
  `p' i = ∑ j, (p j r j i - p i r i j)`, the master equation.
- **Moments of a counted current** (`IsCurrentMoments`): each jump `i → j` adds `d i j` to a counter
  `J`. The expectation values `m1 i = E[J 1_{X = i}]` and `m2 i = E[J² 1_{X = i}]` of the same
  Markov process obey linear equations. They are the first and second derivative at `s = 0` of the
  master equation with the rates `r i j e^{s d i j}`. They are **assumed** here, not derived from a
  probability measure on trajectories.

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

/-- **The first two moments of a counted current** `J` in the stationary state `p`: every jump
`i → j` adds `d i j`. `m1 t i = E[J_t 1_{X_t = i}]` and `m2 t i = E[J_t² 1_{X_t = i}]`, with
`J_0 = 0`. -/
structure IsCurrentMoments (r d : ι → ι → ℝ) (p : ι → ℝ) (m1 m2 : ℝ → ι → ℝ) : Prop where
  initial_first : ∀ i, m1 0 i = 0
  initial_second : ∀ i, m2 0 i = 0
  first : ∀ t i, HasDerivAt (fun u => m1 u i)
    (masterRHS r (m1 t) i + ∑ j, flux r p j i * d j i) t
  second : ∀ t i, HasDerivAt (fun u => m2 u i)
    (masterRHS r (m2 t) i + 2 * ∑ j, flux r (m1 t) j i * d j i
      + ∑ j, flux r p j i * d j i ^ 2) t

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics
