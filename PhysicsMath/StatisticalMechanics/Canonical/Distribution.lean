module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PhysicsMath.StatisticalMechanics.Canonical.Basic

/-!
# Partition function and canonical distribution

The canonical distribution `pᵢ = exp (-β Eᵢ) / Z β` is defined for every real `β`. Nothing here
requires `β > 0`: on a finite system, negative `β` also gives a probability distribution. It is not
an ordinary temperature; see `Temperature.lean` for the sign of `β`.

## Main definitions
- `partitionFunction`: `Z β = ∑ exp (-β Eᵢ)`
- `canonical`: the canonical distribution

## Main results
- `isDistribution_canonical`: it is a probability distribution
- `entropy_canonical`: `S = β U + log Z`
-/

@[expose] public section

open Real

namespace PhysicsMath.StatisticalMechanics.Canonical

variable {ι : Type*} [Fintype ι]

/-- The partition function `Z β = ∑ exp (-β Eᵢ)`. -/
noncomputable def partitionFunction (E : ι → ℝ) (β : ℝ) : ℝ :=
  ∑ i, exp (-β * E i)

/-- The canonical distribution `pᵢ = exp (-β Eᵢ) / Z β`. -/
noncomputable def canonical (E : ι → ℝ) (β : ℝ) (i : ι) : ℝ :=
  exp (-β * E i) / partitionFunction E β

variable [Nonempty ι] (E : ι → ℝ) (β : ℝ)

/-- The partition function is positive. -/
theorem partitionFunction_pos : 0 < partitionFunction E β :=
  Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty

/-- Every microstate has positive probability in the canonical distribution. -/
theorem canonical_pos (i : ι) : 0 < canonical E β i :=
  div_pos (exp_pos _) (partitionFunction_pos E β)

/-- The probabilities of the canonical distribution add up to one. -/
theorem sum_canonical : ∑ i, canonical E β i = 1 := by
  simp only [canonical]
  rw [← Finset.sum_div]
  exact div_self (partitionFunction_pos E β).ne'

/-- The canonical distribution is a probability distribution. -/
theorem isDistribution_canonical : IsDistribution (canonical E β) :=
  ⟨fun i => (canonical_pos E β i).le, sum_canonical E β⟩

/-- `log pᵢ = -β Eᵢ - log Z`. -/
theorem log_canonical (i : ι) :
    log (canonical E β i) = -β * E i - log (partitionFunction E β) := by
  rw [canonical, log_div (exp_ne_zero _) (partitionFunction_pos E β).ne', log_exp]

omit [Nonempty ι] in
/-- `-∑ qᵢ log pᵢ = β ⟨E⟩_q + log Z` for the canonical distribution `p` and any weights `q` with
`∑ qᵢ = 1`, in particular any probability distribution. -/
theorem neg_sum_mul_log_canonical {q : ι → ℝ} (hq : ∑ i, q i = 1) :
    -∑ i, q i * log (canonical E β i)
      = β * meanEnergy E q + log (partitionFunction E β) := by
  -- Weights that add up to one live on a nonempty set of microstates.
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hq
  have h : ∀ i, q i * log (canonical E β i)
      = -β * (q i * E i) - q i * log (partitionFunction E β) := fun i => by
    rw [log_canonical]; ring
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hq, meanEnergy]
  ring

/-- The entropy of the canonical distribution is `S = β U + log Z`. -/
theorem entropy_canonical :
    entropy (canonical E β)
      = β * meanEnergy E (canonical E β) + log (partitionFunction E β) := by
  rw [← neg_sum_mul_log_canonical E β (sum_canonical E β), entropy,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [negMulLog, neg_mul]

end PhysicsMath.StatisticalMechanics.Canonical
