module

public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.Postulates

/-!
# Detailed balance gives a stationary distribution

Weights `w` with `w i r i j = w j r j i` for all pairs are stationary for the rates `r`.

## Physical assumptions
Those of `Postulates`: a Markov jump process with rates that do not depend on time.

## Main results
- `isStationaryDistribution_of_detailedBalance`

## References
- J. Schnakenberg, *Network theory of microscopic and macroscopic behavior of master equation
  systems*, Rev. Mod. Phys. **48**, 571 (1976)
-/

@[expose] public section

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics

/-- Weights in detailed balance, divided by their sum, are a stationary distribution. -/
theorem isStationaryDistribution_of_detailedBalance {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ι → ι → ℝ} {w : ι → ℝ} (h : ∀ i j, w i * r i j = w j * r j i) (Z : ℝ) :
    IsStationaryDistribution r fun i => w i / Z := by
  refine fun i => Finset.sum_eq_zero fun j _ => ?_
  unfold flux
  rcases eq_or_ne j i with rfl | hji
  · simp
  rw [ite_eq_right hji, ite_eq_right hji.symm, div_mul_eq_mul_div, div_mul_eq_mul_div, h,
    sub_self]

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics
