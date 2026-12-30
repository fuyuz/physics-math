module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Finite systems: distributions, mean energy and entropy

A system has finitely many microstates, the elements of a finite type `ι`, and an energy function
`E : ι → ℝ`. A statistical state is a probability distribution on the microstates, that is, a point
`p : ι → ℝ` satisfying `IsDistribution`.

Mathlib's set `stdSimplex` is deprecated in favour of `Convexity.StdSimplex`, whose weights are a
finitely supported function. Plain functions with a predicate are simpler here.

## Units

Units are chosen such that the Boltzmann constant is `k_B = 1`. Hence the entropy is a pure number,
temperature is measured in units of energy, and the inverse temperature `β` in units of inverse
energy. To restore SI units, replace `S` by `S / k_B` and `T` by `k_B T`.

## Main definitions
- `IsDistribution`: probability distributions on the microstates
- `meanEnergy`: the expectation value of the energy
- `energyVariance`: the variance of the energy
- `entropy`: the Gibbs–Shannon entropy `-∑ p log p`

## References
- E. T. Jaynes, *Information Theory and Statistical Mechanics*, Phys. Rev. **106**, 620 (1957)
-/

@[expose] public section

open Real

namespace PhysicsMath.StatisticalMechanics.Canonical

variable {ι : Type*} [Fintype ι]

/-- `p` is a probability distribution: its values are nonnegative and add up to one. -/
structure IsDistribution (p : ι → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  sum_eq_one : ∑ i, p i = 1

/-- A mean of a quantity of absolute value at most `M` has absolute value at most `M`. -/
theorem IsDistribution.abs_sum_mul_le {p a : ι → ℝ} (hp : IsDistribution p) {M : ℝ}
    (ha : ∀ i, |a i| ≤ M) : |∑ i, p i * a i| ≤ M := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun i => p i * M) fun i _ => ?_).trans_eq
    (by rw [← Finset.sum_mul, hp.sum_eq_one, one_mul])
  rw [abs_mul, abs_of_nonneg (hp.nonneg i)]
  exact mul_le_mul_of_nonneg_left (ha i) (hp.nonneg i)

/-- The distribution concentrated on one state. -/
theorem isDistribution_single [DecidableEq ι] (i : ι) :
    IsDistribution (Pi.single i (1 : ℝ)) :=
  ⟨Pi.single_nonneg.2 zero_le_one, Fintype.sum_pi_single' i 1⟩

/-- The mean energy `∑ pᵢ Eᵢ` of the distribution `p`. -/
def meanEnergy (E p : ι → ℝ) : ℝ :=
  ∑ i, p i * E i

/-- The variance `∑ pᵢ (Eᵢ - U)²` of the energy, where `U` is the mean energy. -/
def energyVariance (E p : ι → ℝ) : ℝ :=
  ∑ i, p i * (E i - meanEnergy E p) ^ 2

/-- The entropy `S = -∑ pᵢ log pᵢ` in units of the Boltzmann constant. A microstate of probability
zero contributes nothing. -/
noncomputable def entropy (p : ι → ℝ) : ℝ :=
  ∑ i, negMulLog (p i)

/-- The variance is the second moment minus the square of the mean, for weights that add up to
one. -/
theorem energyVariance_eq (E : ι → ℝ) {p : ι → ℝ} (hp : ∑ i, p i = 1) :
    energyVariance E p = ∑ i, p i * E i ^ 2 - meanEnergy E p ^ 2 := by
  have h : ∀ i, p i * (E i - meanEnergy E p) ^ 2
      = p i * E i ^ 2 - 2 * meanEnergy E p * (p i * E i) + meanEnergy E p ^ 2 * p i :=
    fun i => by ring
  simp only [energyVariance, h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hp]
  simp only [meanEnergy]
  ring

/-- The variance of the energy in a probability distribution is nonnegative. -/
theorem energyVariance_nonneg (E : ι → ℝ) {p : ι → ℝ} (hp : IsDistribution p) :
    0 ≤ energyVariance E p :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hp.nonneg i) (sq_nonneg _)

end PhysicsMath.StatisticalMechanics.Canonical
