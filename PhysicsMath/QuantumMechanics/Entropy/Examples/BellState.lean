module

public import PhysicsMath.QuantumMechanics.Entropy.Pure
public import PhysicsMath.QuantumMechanics.MixedStates.Examples.BellState

/-!
# The entropy of the Bell state

The Bell state of two spins is pure, so the entropy of the whole is `0`, while each spin has the
entropy `log 2`. For classical probability distributions the entropy of a part never exceeds that
of the whole. The mutual information is `2 log 2`, twice what two classical bits can share.

## Main results
- `vonNeumannEntropy_reducedFst_bell`: `S(A) = log 2`
- `vonNeumannEntropy_lt_reducedFst_bell`: `S(AB) < S(A)`
- `mutualInformation_bell`: `I(A:B) = 2 log 2`

## References
- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, §11.3
-/

@[expose] public section

open Real

namespace PhysicsMath.QuantumMechanics.Entropy

open Foundations Foundations.SpinHalf Composite MixedStates MixedStates.DensityOperator

/-- **Each spin of a Bell state has the entropy `log 2`**, the largest possible. -/
theorem vonNeumannEntropy_reducedFst_bell :
    vonNeumannEntropy (ofState bell).reducedFst = log 2 := by
  have h : Module.finrank ℂ Spinor = 2 := finrank_euclideanSpace_fin
  have := (vonNeumannEntropy_eq_log_finrank_iff (ofState bell).reducedFst).mpr (by
    rw [reducedFst_bell, h, Nat.cast_ofNat])
  rwa [h, Nat.cast_ofNat] at this

/-- **The entropy of a part can exceed that of the whole.** -/
theorem vonNeumannEntropy_lt_reducedFst_bell :
    vonNeumannEntropy (ofState bell) < vonNeumannEntropy (ofState bell).reducedFst := by
  rw [vonNeumannEntropy_ofState, vonNeumannEntropy_reducedFst_bell]
  exact log_pos one_lt_two

/-- The mutual information of the two spins of a Bell state is `2 log 2`. -/
theorem mutualInformation_bell : mutualInformation (ofState bell) = 2 * log 2 := by
  rw [mutualInformation, ← vonNeumannEntropy_reducedFst_eq_reducedSnd,
    vonNeumannEntropy_reducedFst_bell, vonNeumannEntropy_ofState]
  ring

end PhysicsMath.QuantumMechanics.Entropy
