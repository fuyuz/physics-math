module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Statistical states of systems with infinitely many microstates

The microstates form a measure space `(Ω, m)`. The *reference measure* `m` says how microstates are
counted: it is the counting measure for a system with countably many microstates, such as the
occupation numbers of bosons, and the phase space volume in units of `N! h^{3N}` for a classical
gas. It belongs to the description of the system. A statistical state is a probability density
`ρ` with respect to `m`, and the energy of a microstate is `H : Ω → ℝ`.

Units are chosen such that the Boltzmann constant is `k_B = 1`.

## Main definitions
- `IsState`: probability densities with finite mean energy and finite entropy
- `expectation`: the mean value `∫ ρ f dm`
- `stateEntropy`: the entropy `-∫ ρ log ρ dm`
- `statePartitionFunction`: `Z = ∫ exp (-β H) dm`
- `gibbsDensity`: the canonical density `exp (-β H) / Z`
- `IsGibbsIntegrable`: `Z` and the canonical mean energy are finite

## References
- E. T. Jaynes, *Information Theory and Statistical Mechanics*, Phys. Rev. **106**, 620 (1957)
-/

@[expose] public section

open Real MeasureTheory

namespace PhysicsMath.StatisticalMechanics.GrandCanonical

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The mean value `∫ ρ f dm` of the quantity `f` in the state with density `ρ`. -/
noncomputable def expectation (m : Measure Ω) (ρ f : Ω → ℝ) : ℝ :=
  ∫ x, ρ x * f x ∂m

/-- The entropy `S = -∫ ρ log ρ dm` of the density `ρ`, in units of the Boltzmann constant. Its
value depends on the reference measure `m`. -/
noncomputable def stateEntropy (m : Measure Ω) (ρ : Ω → ℝ) : ℝ :=
  ∫ x, negMulLog (ρ x) ∂m

/-- `ρ` is a statistical state of the system with energy `H`: a probability density with respect to
`m`, whose mean energy and entropy are finite. -/
structure IsState (m : Measure Ω) (H ρ : Ω → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ ρ x
  integrable : Integrable ρ m
  integral_eq_one : ∫ x, ρ x ∂m = 1
  integrable_energy : Integrable (fun x => ρ x * H x) m
  integrable_entropy : Integrable (fun x => negMulLog (ρ x)) m

/-- The partition function `Z = ∫ exp (-β H) dm`. -/
noncomputable def statePartitionFunction (m : Measure Ω) (H : Ω → ℝ) (β : ℝ) : ℝ :=
  ∫ x, exp (-β * H x) ∂m

/-- The canonical density `exp (-β H) / Z` at inverse temperature `β`. -/
noncomputable def gibbsDensity (m : Measure Ω) (H : Ω → ℝ) (β : ℝ) (x : Ω) : ℝ :=
  exp (-β * H x) / statePartitionFunction m H β

/-- The system has a canonical state at inverse temperature `β`: the partition function and the mean
energy are finite. For a system with infinitely many microstates this restricts `β`. -/
structure IsGibbsIntegrable (m : Measure Ω) (H : Ω → ℝ) (β : ℝ) : Prop where
  integrable_weight : Integrable (fun x => exp (-β * H x)) m
  integrable_energy : Integrable (fun x => exp (-β * H x) * H x) m

end PhysicsMath.StatisticalMechanics.GrandCanonical
