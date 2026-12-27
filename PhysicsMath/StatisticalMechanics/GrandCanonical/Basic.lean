module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhysicsMath.StatisticalMechanics.Canonical.Fluctuation
public import PhysicsMath.StatisticalMechanics.Canonical.Gibbs

/-!
# The grand canonical distribution of a system with finitely many microstates

A system that exchanges both energy and particles with a reservoir. It has finitely many
microstates `i`, with energy `E i` and particle number `N i`. The particle number is allowed to be
any real function, so it may be any second additive quantity that the system exchanges; for
particles it takes the values `0, 1, 2, …`.

The grand canonical distribution `pᵢ = exp (-β (Eᵢ - μ Nᵢ)) / Ξ` is the canonical distribution of
the function `E - μ N`. Hence everything here follows from the results about the canonical ensemble,
and no new assumption is used. It is defined for all real `β` and `μ`; `T = 1/β` is an ordinary
temperature only for `β > 0`, and `μ` is the chemical potential, in units of energy.

## Physical assumptions
- The principle of maximum entropy (`Canonical.IsEquilibrium`), applied to the function `E - μ N`.

## Main definitions
- `grandEnergy`: `E - μ N`
- `grandPartitionFunction`: `Ξ = ∑ exp (-β (Eᵢ - μ Nᵢ))`
- `grandCanonical`: the grand canonical distribution

## Main results
- `entropy_le_entropy_grandCanonical`: it has the largest entropy among all distributions with the
  same mean energy and mean particle number
- `eq_grandCanonical_of_entropy_le`: and it is the only one
- `meanNumber_eq_deriv`: `⟨N⟩ = β⁻¹ ∂ log Ξ/∂μ`
- `hasDerivAt_meanNumber`: `∂⟨N⟩/∂μ = β Var N`
- `numberVariance_eq_deriv_deriv`: `Var N = β⁻² ∂² log Ξ/∂μ²`

## References
- L. D. Landau, E. M. Lifshitz, *Statistical Physics*, §35
-/

@[expose] public section

open Real PhysicsMath.StatisticalMechanics.Canonical

namespace PhysicsMath.StatisticalMechanics.GrandCanonical

variable {ι : Type*} [Fintype ι] {E N p : ι → ℝ} {β μ : ℝ}

/-- The function `Eᵢ - μ Nᵢ`: the energy of a microstate minus the energy `μ` per particle that the
reservoir gives up with it. -/
def grandEnergy (E N : ι → ℝ) (μ : ℝ) (i : ι) : ℝ :=
  E i - μ * N i

/-- The grand partition function `Ξ = ∑ exp (-β (Eᵢ - μ Nᵢ))`. -/
noncomputable def grandPartitionFunction (E N : ι → ℝ) (β μ : ℝ) : ℝ :=
  partitionFunction (grandEnergy E N μ) β

/-- The grand canonical distribution `pᵢ = exp (-β (Eᵢ - μ Nᵢ)) / Ξ`: the state of a system in
equilibrium with a reservoir of energy and particles, at inverse temperature `β` and chemical
potential `μ`. -/
noncomputable def grandCanonical (E N : ι → ℝ) (β μ : ℝ) : ι → ℝ :=
  canonical (grandEnergy E N μ) β

/-- The variance of the particle number in the distribution `p`. -/
def numberVariance (N p : ι → ℝ) : ℝ :=
  energyVariance N p

/-- The mean of `E - μ N` is `⟨E⟩ - μ ⟨N⟩`. -/
theorem meanEnergy_grandEnergy (E N p : ι → ℝ) (μ : ℝ) :
    meanEnergy (grandEnergy E N μ) p = meanEnergy E p - μ * meanEnergy N p := by
  simp only [meanEnergy, grandEnergy, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

variable [Nonempty ι]

/-- The grand partition function is positive. -/
theorem grandPartitionFunction_pos (E N : ι → ℝ) (β μ : ℝ) :
    0 < grandPartitionFunction E N β μ :=
  partitionFunction_pos _ _

/-- The grand canonical distribution is a probability distribution. -/
theorem isDistribution_grandCanonical (E N : ι → ℝ) (β μ : ℝ) :
    IsDistribution (grandCanonical E N β μ) :=
  isDistribution_canonical _ _

/-- The grand canonical distribution is an equilibrium state for the function `E - μ N`. -/
theorem isEquilibrium_grandCanonical (E N : ι → ℝ) (β μ : ℝ) :
    IsEquilibrium (grandEnergy E N μ)
      (meanEnergy (grandEnergy E N μ) (grandCanonical E N β μ)) (grandCanonical E N β μ) :=
  isEquilibrium_canonical _ _

omit [Nonempty ι] in
/-- A distribution with the mean energy and the mean particle number of the grand canonical one has
the same mean of `E - μ N`. -/
private theorem meanEnergy_grandEnergy_eq
    (hE : meanEnergy E p = meanEnergy E (grandCanonical E N β μ))
    (hN : meanEnergy N p = meanEnergy N (grandCanonical E N β μ)) :
    meanEnergy (grandEnergy E N μ) p
      = meanEnergy (grandEnergy E N μ) (canonical (grandEnergy E N μ) β) := by
  rw [meanEnergy_grandEnergy, meanEnergy_grandEnergy, hE, hN, grandCanonical]

/-- **The grand canonical distribution has the largest entropy** among all probability
distributions with the same mean energy and the same mean particle number. -/
theorem entropy_le_entropy_grandCanonical (hp : IsDistribution p)
    (hE : meanEnergy E p = meanEnergy E (grandCanonical E N β μ))
    (hN : meanEnergy N p = meanEnergy N (grandCanonical E N β μ)) :
    entropy p ≤ entropy (grandCanonical E N β μ) :=
  entropy_le_entropy_canonical hp (meanEnergy_grandEnergy_eq hE hN)

/-- A distribution with the same mean energy and mean particle number, and at least the entropy of
the grand canonical distribution, is that distribution. -/
theorem eq_grandCanonical_of_entropy_le (hp : IsDistribution p)
    (hE : meanEnergy E p = meanEnergy E (grandCanonical E N β μ))
    (hN : meanEnergy N p = meanEnergy N (grandCanonical E N β μ))
    (hS : entropy (grandCanonical E N β μ) ≤ entropy p) : p = grandCanonical E N β μ :=
  (entropy_eq_entropy_canonical_iff hp (meanEnergy_grandEnergy_eq hE hN)).mp
    (le_antisymm (entropy_le_entropy_grandCanonical hp hE hN) hS)

/-- `S = β (U - μ ⟨N⟩) + log Ξ`. -/
theorem entropy_grandCanonical (E N : ι → ℝ) (β μ : ℝ) :
    entropy (grandCanonical E N β μ)
      = β * (meanEnergy E (grandCanonical E N β μ) - μ * meanEnergy N (grandCanonical E N β μ))
        + log (grandPartitionFunction E N β μ) := by
  rw [← meanEnergy_grandEnergy]
  exact entropy_canonical _ _

/-- `∂ log Ξ/∂β = -⟨E - μ N⟩`. -/
theorem hasDerivAt_log_grandPartitionFunction_beta (E N : ι → ℝ) (β μ : ℝ) :
    HasDerivAt (fun b => log (grandPartitionFunction E N b μ))
      (-(meanEnergy E (grandCanonical E N β μ) - μ * meanEnergy N (grandCanonical E N β μ))) β := by
  rw [← meanEnergy_grandEnergy]
  exact hasDerivAt_log_partitionFunction _ _

omit [Fintype ι] [Nonempty ι] in
private theorem hasDerivAt_weight (E N : ι → ℝ) (β μ : ℝ) (i : ι) :
    HasDerivAt (fun m => exp (-β * grandEnergy E N m i))
      (exp (-β * grandEnergy E N μ i) * (β * N i)) μ := by
  have h : HasDerivAt (fun m => -β * grandEnergy E N m i) (β * N i) μ := by
    unfold grandEnergy
    exact ((((hasDerivAt_id μ).mul_const (N i)).const_sub (E i)).const_mul (-β)).congr_deriv
      (by ring)
  exact h.exp

omit [Nonempty ι] in
private theorem meanNumber_grandCanonical (E N : ι → ℝ) (β μ : ℝ) :
    meanEnergy N (grandCanonical E N β μ)
      = (∑ i, exp (-β * grandEnergy E N μ i) * N i) / grandPartitionFunction E N β μ := by
  simp only [meanEnergy, grandCanonical, canonical, grandPartitionFunction,
    div_mul_eq_mul_div, Finset.sum_div]

omit [Nonempty ι] in
private theorem hasDerivAt_grandPartitionFunction (E N : ι → ℝ) (β μ : ℝ) :
    HasDerivAt (fun m => grandPartitionFunction E N β m)
      (β * ∑ i, exp (-β * grandEnergy E N μ i) * N i) μ := by
  refine (HasDerivAt.fun_sum fun i _ => hasDerivAt_weight E N β μ i).congr_deriv ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `∂ log Ξ/∂μ = β ⟨N⟩`. -/
theorem hasDerivAt_log_grandPartitionFunction_mu (E N : ι → ℝ) (β μ : ℝ) :
    HasDerivAt (fun m => log (grandPartitionFunction E N β m))
      (β * meanEnergy N (grandCanonical E N β μ)) μ := by
  refine ((hasDerivAt_grandPartitionFunction E N β μ).log
    (grandPartitionFunction_pos E N β μ).ne').congr_deriv ?_
  rw [meanNumber_grandCanonical, mul_div_assoc]

/-- **The mean particle number** is `⟨N⟩ = β⁻¹ ∂ log Ξ/∂μ`, for `β ≠ 0`. -/
theorem meanNumber_eq_deriv (E N : ι → ℝ) (hβ : β ≠ 0) (μ : ℝ) :
    meanEnergy N (grandCanonical E N β μ)
      = β⁻¹ * deriv (fun m => log (grandPartitionFunction E N β m)) μ := by
  rw [(hasDerivAt_log_grandPartitionFunction_mu E N β μ).deriv, inv_mul_cancel_left₀ hβ]

/-- `∂⟨N⟩/∂μ = β Var N`: the response of the particle number to the chemical potential is given by
its fluctuations. -/
theorem hasDerivAt_meanNumber (E N : ι → ℝ) (β μ : ℝ) :
    HasDerivAt (fun m => meanEnergy N (grandCanonical E N β m))
      (β * numberVariance N (grandCanonical E N β μ)) μ := by
  have hZ := (grandPartitionFunction_pos E N β μ).ne'
  have hnum : HasDerivAt (fun m => ∑ i, exp (-β * grandEnergy E N m i) * N i)
      (β * ∑ i, exp (-β * grandEnergy E N μ i) * N i ^ 2) μ := by
    refine (HasDerivAt.fun_sum fun i _ => (hasDerivAt_weight E N β μ i).mul_const
      (N i)).congr_deriv ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hfun : (fun m => meanEnergy N (grandCanonical E N β m))
      = fun m => (∑ i, exp (-β * grandEnergy E N m i) * N i) / grandPartitionFunction E N β m :=
    funext (meanNumber_grandCanonical E N β)
  rw [hfun]
  refine (hnum.div (hasDerivAt_grandPartitionFunction E N β μ) hZ).congr_deriv ?_
  -- The variance is the second moment minus the square of the mean.
  have hvar : numberVariance N (grandCanonical E N β μ)
      = ∑ i, grandCanonical E N β μ i * N i ^ 2
        - meanEnergy N (grandCanonical E N β μ) ^ 2 := by
    set m := meanEnergy N (grandCanonical E N β μ) with hm
    have hsq : ∀ i, grandCanonical E N β μ i * (N i - m) ^ 2
        = grandCanonical E N β μ i * N i ^ 2 - 2 * m * (grandCanonical E N β μ i * N i)
          + m ^ 2 * grandCanonical E N β μ i := fun i => by ring
    simp only [numberVariance, energyVariance, ← hm, hsq, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum,
      (isDistribution_grandCanonical E N β μ).sum_eq_one]
    rw [show ∑ i, grandCanonical E N β μ i * N i = m from hm.symm]
    ring
  have hsecond : ∑ i, grandCanonical E N β μ i * N i ^ 2
      = (∑ i, exp (-β * grandEnergy E N μ i) * N i ^ 2) / grandPartitionFunction E N β μ := by
    simp only [grandCanonical, canonical, grandPartitionFunction, div_mul_eq_mul_div,
      Finset.sum_div]
  rw [hvar, hsecond, meanNumber_grandCanonical]
  field_simp

/-- **The variance of the particle number** is `Var N = β⁻² ∂² log Ξ/∂μ²`, for `β ≠ 0`. -/
theorem numberVariance_eq_deriv_deriv (E N : ι → ℝ) (hβ : β ≠ 0) (μ : ℝ) :
    numberVariance N (grandCanonical E N β μ)
      = (β ^ 2)⁻¹ * deriv (deriv fun m => log (grandPartitionFunction E N β m)) μ := by
  have h : deriv (fun m => log (grandPartitionFunction E N β m))
      = fun m => β * meanEnergy N (grandCanonical E N β m) :=
    funext fun m => (hasDerivAt_log_grandPartitionFunction_mu E N β m).deriv
  rw [h, ((hasDerivAt_meanNumber E N β μ).const_mul β).deriv]
  field_simp

end PhysicsMath.StatisticalMechanics.GrandCanonical
