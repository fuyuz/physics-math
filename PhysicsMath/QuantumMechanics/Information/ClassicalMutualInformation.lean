module

public import PhysicsMath.StatisticalMechanics.InformationThermodynamics.MutualInformation

/-!
# Classical mutual information

For two random variables `X` and `Y` with the joint distribution `P` the mutual information is the
relative entropy of `P` to the product of its marginals, `I(X:Y) = D(P ‖ P_X P_Y)`. It is the
information that one variable carries about the other, measured with the natural logarithm (nats).
It equals `H(X) + H(Y) - H(X,Y)`.

The relative entropy is `relEntropy` of `StatisticalMechanics/FluctuationTheorems`, the entropy and
the marginal distributions are those of `StatisticalMechanics/Canonical`, and the identity is that
of `StatisticalMechanics/InformationThermodynamics/MutualInformation`. No physical assumption is
made here.

## Main definitions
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

/-- The **mutual information** `I(X:Y) = D(P ‖ P_X P_Y)` of the joint distribution `P`, in nats. -/
noncomputable def classicalMutualInformation (P : κ × μ → ℝ) : ℝ :=
  relEntropy P (productDistribution (marginalFst P) (marginalSnd P))

variable {P : κ × μ → ℝ}

/-- **`I(X:Y) = H(X) + H(Y) - H(X,Y)`**. -/
theorem classicalMutualInformation_eq_entropy (hP : ∀ k, 0 ≤ P k) :
    classicalMutualInformation P
      = entropy (marginalFst P) + entropy (marginalSnd P) - entropy P :=
  (StatisticalMechanics.InformationThermodynamics.mutualInformation_eq_relEntropy hP).symm

/-- The mutual information is nonnegative. -/
theorem classicalMutualInformation_nonneg (hP : IsDistribution P) :
    0 ≤ classicalMutualInformation P := by
  rw [classicalMutualInformation_eq_entropy hP.nonneg]
  exact StatisticalMechanics.InformationThermodynamics.mutualInformation_nonneg hP

end PhysicsMath.QuantumMechanics.Information
