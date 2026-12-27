module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhysicsMath.StatisticalMechanics.Canonical.Distribution

/-!
# Derivatives of the partition function

The mean energy and the energy fluctuations of the canonical distribution follow from `log Z`.
These identities hold for every real `β`.

## Main results
- `hasDerivAt_log_partitionFunction`: `d(log Z)/dβ = -U`
- `hasStrictDerivAt_meanEnergy_canonical`: `dU/dβ = -Var E`
- `deriv_deriv_log_partitionFunction`: `d²(log Z)/dβ² = Var E`
- `deriv_deriv_log_partitionFunction_nonneg`: `log Z` has nonnegative second derivative

## References
- L. D. Landau, E. M. Lifshitz, *Statistical Physics*, §31
-/

@[expose] public section

open Real

namespace PhysicsMath.StatisticalMechanics.Canonical

variable {ι : Type*} [Fintype ι]

private theorem hasStrictDerivAt_boltzmannFactor (a β : ℝ) :
    HasStrictDerivAt (fun b => exp (-b * a)) (exp (-β * a) * -a) β := by
  have h := ((hasStrictDerivAt_id β).neg.mul_const a).exp
  simpa using h

private theorem hasStrictDerivAt_partitionFunction (E : ι → ℝ) (β : ℝ) :
    HasStrictDerivAt (partitionFunction E) (∑ i, exp (-β * E i) * -E i) β :=
  HasStrictDerivAt.fun_sum fun i _ => hasStrictDerivAt_boltzmannFactor (E i) β

variable [Nonempty ι] (E : ι → ℝ) (β : ℝ)

omit [Nonempty ι] in
/-- The mean energy of the canonical distribution is `∑ Eᵢ exp (-β Eᵢ) / Z`. -/
theorem meanEnergy_canonical :
    meanEnergy E (canonical E β) = (∑ i, exp (-β * E i) * E i) / partitionFunction E β := by
  simp only [meanEnergy, canonical, div_mul_eq_mul_div, Finset.sum_div]

/-- `d(log Z)/dβ = -U`: the mean energy is `U = -d(log Z)/dβ`. -/
theorem hasDerivAt_log_partitionFunction :
    HasDerivAt (fun b => log (partitionFunction E b))
      (-meanEnergy E (canonical E β)) β := by
  have h := (hasStrictDerivAt_partitionFunction E β).hasDerivAt.log
    (partitionFunction_pos E β).ne'
  refine h.congr_deriv ?_
  rw [meanEnergy_canonical, ← neg_div, ← Finset.sum_neg_distrib]
  simp only [mul_neg]

/-- `dU/dβ = -Var E` for the canonical distribution. -/
theorem hasStrictDerivAt_meanEnergy_canonical :
    HasStrictDerivAt (fun b => meanEnergy E (canonical E b))
      (-energyVariance E (canonical E β)) β := by
  have hZ := (partitionFunction_pos E β).ne'
  have hnum : HasStrictDerivAt (fun b => ∑ i, exp (-b * E i) * E i)
      (∑ i, exp (-β * E i) * -E i * E i) β :=
    HasStrictDerivAt.fun_sum fun i _ => (hasStrictDerivAt_boltzmannFactor (E i) β).mul_const _
  have h := hnum.div (hasStrictDerivAt_partitionFunction E β) hZ
  have hfun : (fun b => meanEnergy E (canonical E b))
      = fun b => (∑ i, exp (-b * E i) * E i) / partitionFunction E b :=
    funext (meanEnergy_canonical E)
  rw [hfun]
  refine h.congr_deriv ?_
  -- The variance is the second moment minus the square of the mean.
  have hvar : energyVariance E (canonical E β)
      = ∑ i, canonical E β i * E i ^ 2 - meanEnergy E (canonical E β) ^ 2 := by
    have hsq : ∀ i, canonical E β i * (E i - meanEnergy E (canonical E β)) ^ 2
        = canonical E β i * E i ^ 2
          - 2 * meanEnergy E (canonical E β) * (canonical E β i * E i)
          + meanEnergy E (canonical E β) ^ 2 * canonical E β i := fun i => by ring
    simp only [energyVariance, hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, sum_canonical]
    simp only [meanEnergy]
    ring
  have hsecond : ∑ i, canonical E β i * E i ^ 2
      = (∑ i, exp (-β * E i) * E i ^ 2) / partitionFunction E β := by
    simp only [canonical, div_mul_eq_mul_div, Finset.sum_div]
  have h₁ : ∑ i, exp (-β * E i) * -E i * E i = -∑ i, exp (-β * E i) * E i ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h₂ : ∑ i, exp (-β * E i) * -E i = -∑ i, exp (-β * E i) * E i := by
    simp only [mul_neg, Finset.sum_neg_distrib]
  rw [hvar, hsecond, meanEnergy_canonical, h₁, h₂]
  field_simp
  ring

/-- `d²(log Z)/dβ²` is the variance of the energy. -/
theorem deriv_deriv_log_partitionFunction :
    deriv (deriv fun b => log (partitionFunction E b)) β
      = energyVariance E (canonical E β) := by
  have h : deriv (fun b => log (partitionFunction E b))
      = fun b => -meanEnergy E (canonical E b) :=
    funext fun b => (hasDerivAt_log_partitionFunction E b).deriv
  rw [h]
  exact ((hasStrictDerivAt_meanEnergy_canonical E β).hasDerivAt.neg.congr_deriv (neg_neg _)).deriv

/-- The second derivative of `log Z` is nonnegative. -/
theorem deriv_deriv_log_partitionFunction_nonneg :
    0 ≤ deriv (deriv fun b => log (partitionFunction E b)) β := by
  rw [deriv_deriv_log_partitionFunction]
  exact energyVariance_nonneg E (isDistribution_canonical E β)

end PhysicsMath.StatisticalMechanics.Canonical
