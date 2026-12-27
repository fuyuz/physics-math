module

public import PhysicsMath.StatisticalMechanics.Canonical.Composite
public import PhysicsMath.StatisticalMechanics.FluctuationTheorems.RelativeEntropy

/-!
# Classical mutual information

For two random variables `X` and `Y` with the joint distribution `P` the mutual information is the
relative entropy of `P` to the product of its marginals, `I(X:Y) = D(P ‖ P_X P_Y)`. It is the
information that one variable carries about the other, measured with the natural logarithm (nats).
It equals `H(X) + H(Y) - H(X,Y)`.

The relative entropy is `relEntropy` of `StatisticalMechanics/FluctuationTheorems` and the entropy
is `entropy` of `StatisticalMechanics/Canonical`. No physical assumption is made here.

## Main definitions
- `marginalFst P`, `marginalSnd P`: the distributions of `X` and of `Y`
- `classicalMutualInformation P`: `D(P ‖ P_X P_Y)`

## Main results
- `classicalMutualInformation_eq_entropy`: `I = H(X) + H(Y) - H(X,Y)`
- `classicalMutualInformation_nonneg`

## References
- T. M. Cover, J. A. Thomas, *Elements of Information Theory*, §2.3, §2.4
-/

@[expose] public section

open Real

namespace PhysicsMath.QuantumMechanics.Information

open StatisticalMechanics.Canonical StatisticalMechanics.FluctuationTheorems

variable {κ μ : Type*} [Fintype κ] [Fintype μ]

/-- The distribution of the first variable `X` of the joint distribution `P`. -/
def marginalFst (P : κ × μ → ℝ) (x : κ) : ℝ := ∑ y, P (x, y)

/-- The distribution of the second variable `Y` of the joint distribution `P`. -/
def marginalSnd (P : κ × μ → ℝ) (y : μ) : ℝ := ∑ x, P (x, y)

/-- The **mutual information** `I(X:Y) = D(P ‖ P_X P_Y)` of the joint distribution `P`, in nats. -/
noncomputable def classicalMutualInformation (P : κ × μ → ℝ) : ℝ :=
  relEntropy P (productDistribution (marginalFst P) (marginalSnd P))

variable {P : κ × μ → ℝ}

/-- The first marginal of a probability distribution is a probability distribution. -/
theorem isDistribution_marginalFst (hP : IsDistribution P) : IsDistribution (marginalFst P) :=
  ⟨fun _ => Finset.sum_nonneg fun _ _ => hP.nonneg _,
    (Fintype.sum_prod_type P).symm.trans hP.sum_eq_one⟩

/-- The second marginal of a probability distribution is a probability distribution. -/
theorem isDistribution_marginalSnd (hP : IsDistribution P) : IsDistribution (marginalSnd P) :=
  ⟨fun _ => Finset.sum_nonneg fun _ _ => hP.nonneg _,
    (Fintype.sum_prod_type_right P).symm.trans hP.sum_eq_one⟩

/-- A pair can only occur if both of its members can: `P` is supported on `P_X P_Y`. -/
theorem eq_zero_of_productDistribution_marginal_eq_zero (hP : IsDistribution P) (k : κ × μ)
    (h : productDistribution (marginalFst P) (marginalSnd P) k = 0) : P k = 0 := by
  obtain ⟨x, y⟩ := k
  rcases mul_eq_zero.mp h with h | h
  · exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => hP.nonneg _).mp h y (Finset.mem_univ _)
  · exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => hP.nonneg _).mp h x (Finset.mem_univ _)

/-- **`I(X:Y) = H(X) + H(Y) - H(X,Y)`**. -/
theorem classicalMutualInformation_eq_entropy (hP : IsDistribution P) :
    classicalMutualInformation P
      = entropy (marginalFst P) + entropy (marginalSnd P) - entropy P := by
  have h : ∀ k : κ × μ, P k * log (P k / productDistribution (marginalFst P) (marginalSnd P) k)
      = P k * log (P k) - P k * log (marginalFst P k.1) - P k * log (marginalSnd P k.2) := by
    intro k
    by_cases hk : P k = 0
    · simp [hk]
    have h0 := mt (eq_zero_of_productDistribution_marginal_eq_zero hP k) hk
    rw [productDistribution] at h0 ⊢
    rw [log_div hk h0, log_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)]
    ring
  have hX : ∑ k : κ × μ, P k * log (marginalFst P k.1) = -entropy (marginalFst P) := by
    rw [Fintype.sum_prod_type, entropy, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    rw [← Finset.sum_mul, negMulLog, neg_mul, neg_neg, marginalFst]
  have hY : ∑ k : κ × μ, P k * log (marginalSnd P k.2) = -entropy (marginalSnd P) := by
    rw [Fintype.sum_prod_type_right, entropy, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only
    rw [← Finset.sum_mul, negMulLog, neg_mul, neg_neg, marginalSnd]
  have hXY : ∑ k, P k * log (P k) = -entropy P := by
    rw [entropy, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [negMulLog, neg_mul, neg_neg]
  simp only [classicalMutualInformation, relEntropy, h, Finset.sum_sub_distrib, hX, hY, hXY]
  ring

/-- The mutual information is nonnegative. -/
theorem classicalMutualInformation_nonneg (hP : IsDistribution P) :
    0 ≤ classicalMutualInformation P :=
  relEntropy_nonneg hP
    (isDistribution_productDistribution (isDistribution_marginalFst hP)
      (isDistribution_marginalSnd hP))
    (eq_zero_of_productDistribution_marginal_eq_zero hP)

end PhysicsMath.QuantumMechanics.Information
