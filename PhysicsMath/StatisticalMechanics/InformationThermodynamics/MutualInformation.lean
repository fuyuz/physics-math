module

public import PhysicsMath.StatisticalMechanics.Canonical.Composite
public import PhysicsMath.StatisticalMechanics.FluctuationTheorems.RelativeEntropy

/-!
# The mutual information of two systems

For two systems with a joint probability distribution `p` of their microstates the mutual
information is `H(S) + H(M) - H(SM)`. It is the relative entropy of `p` to the product of its
marginals, hence never negative. No physical assumption is made here.

## Main definitions
- `mutualInformation`

## Main results
- `mutualInformation_eq_relEntropy`: it is the relative entropy to the product of the marginals
- `mutualInformation_nonneg`: subadditivity of the Shannon entropy
- `mutualInformation_productDistribution`: it vanishes for independent systems

## References
- T. M. Cover, J. A. Thomas, *Elements of Information Theory*, §2.3, §2.4
-/

@[expose] public section

open Real

namespace PhysicsMath.StatisticalMechanics.InformationThermodynamics

open Canonical FluctuationTheorems

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {p : ι × κ → ℝ}

/-- The mutual information `H(S) + H(M) - H(SM)`. -/
noncomputable def mutualInformation (p : ι × κ → ℝ) : ℝ :=
  entropy (marginalFst p) + entropy (marginalSnd p) - entropy p

/-- The mutual information is the relative entropy to the product of the marginals. -/
theorem mutualInformation_eq_relEntropy (hp : ∀ z, 0 ≤ p z) :
    mutualInformation p
      = relEntropy p (productDistribution (marginalFst p) (marginalSnd p)) := by
  have h : ∀ z : ι × κ, p z * log (p z / (marginalFst p z.1 * marginalSnd p z.2))
      = -negMulLog (p z) - p z * log (marginalFst p z.1) - p z * log (marginalSnd p z.2) :=
    fun z => by
      rcases eq_or_ne (p z) 0 with hz | hz
      · simp [hz]
      have hm : marginalFst p z.1 * marginalSnd p z.2 ≠ 0 :=
        fun h => hz (eq_zero_of_productDistribution_marginal_eq_zero hp z h)
      rw [log_div hz hm, log_mul (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm), negMulLog]
      ring
  have h1 : ∑ z : ι × κ, p z * log (marginalFst p z.1) = -entropy (marginalFst p) := by
    rw [Fintype.sum_prod_type, entropy, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [← Finset.sum_mul, negMulLog, neg_mul, neg_neg, marginalFst]
  have h2 : ∑ z : ι × κ, p z * log (marginalSnd p z.2) = -entropy (marginalSnd p) := by
    rw [Fintype.sum_prod_type_right, entropy, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    rw [← Finset.sum_mul, negMulLog, neg_mul, neg_neg, marginalSnd]
  simp only [relEntropy, productDistribution, h, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, h1, h2, mutualInformation, entropy]
  ring

/-- **The mutual information is nonnegative** (subadditivity of the Shannon entropy). -/
theorem mutualInformation_nonneg (hp : IsDistribution p) : 0 ≤ mutualInformation p := by
  rw [mutualInformation_eq_relEntropy hp.nonneg]
  exact relEntropy_nonneg hp (isDistribution_productDistribution
    (isDistribution_marginalFst hp) (isDistribution_marginalSnd hp))
    (eq_zero_of_productDistribution_marginal_eq_zero hp.nonneg)

/-- A product distribution carries no mutual information. -/
theorem mutualInformation_productDistribution {a : ι → ℝ} {b : κ → ℝ} (ha : ∑ i, a i = 1)
    (hb : ∑ j, b j = 1) :
    marginalFst (productDistribution a b) = a ∧ marginalSnd (productDistribution a b) = b ∧
      mutualInformation (productDistribution a b) = 0 := by
  have h1 := marginalFst_productDistribution a hb
  have h2 := marginalSnd_productDistribution ha b
  refine ⟨h1, h2, ?_⟩
  rw [mutualInformation, h1, h2, entropy_productDistribution ha hb, sub_self]

end PhysicsMath.StatisticalMechanics.InformationThermodynamics
