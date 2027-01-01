module

public import PhysicsMath.QuantumMechanics.Composite.Measurement

/-!
# No-signalling

Whatever is measured on the second part, the probabilities of the outcomes on the first part are
the same. This holds in every state, in particular in entangled ones, so the choice of measurement
on one part cannot be used to send a message to the other.

This is a statement about probabilities that are not conditioned on the outcome on the other part.
The state after a measurement (projection postulate) is not part of this theory.

## Main results
- `IsJointLocalMeasurement.sum_snd`: the marginal probabilities are the Born probabilities of
  `P i ⊗ 1`
- `no_signalling`: the marginals do not depend on the measurement on the second part

## References
- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, §2.4.3
- G. C. Ghirardi, A. Rimini, T. Weber, *A general argument against superluminal transmission through
  the quantum mechanical measurement process*, Lett. Nuovo Cimento 27, 293 (1980)
-/

@[expose] public section

open scoped TensorProduct

namespace PhysicsMath.QuantumMechanics.Composite

open Foundations

variable {H₁ H₂ : Type*}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
  [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
  [CompleteSpace H₂]
variable {ι κ κ' : Type*} [Fintype ι] [Fintype κ] [Fintype κ']
variable {M₁ : ProjectiveMeasurement H₁ ι} {ψ : State (H₁ ⊗[ℂ] H₂)}

/-- The probability of the outcome `i` on the first part, summed over the outcomes on the second
part, is `‖(P i ⊗ 1) ψ‖²`. -/
theorem IsJointLocalMeasurement.sum_snd {M₂ : ProjectiveMeasurement H₂ κ}
    {N : ProjectiveMeasurement (H₁ ⊗[ℂ] H₂) (ι × κ)} (hN : IsJointLocalMeasurement M₁ M₂ N)
    {p : ι × κ → ℝ} (hp : IsBornDistribution N ψ p) (i : ι) :
    ∑ j, p (i, j) = ‖(M₁.proj i).rTensor H₂ ψ.vec‖ ^ 2 := by
  rw [← (localSnd (H₁ := H₁) M₂).sum_norm_sq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hp.born, hN.proj_eq, mapL_apply_eq_lTensor_rTensor]
  rfl

/-- The marginal probabilities on the first part are the Born probabilities of the measurement of
the first part alone. -/
theorem IsJointLocalMeasurement.isBornDistribution_sum_snd {M₂ : ProjectiveMeasurement H₂ κ}
    {N : ProjectiveMeasurement (H₁ ⊗[ℂ] H₂) (ι × κ)} (hN : IsJointLocalMeasurement M₁ M₂ N)
    {p : ι × κ → ℝ} (hp : IsBornDistribution N ψ p) :
    IsBornDistribution (localFst M₁) ψ (fun i => ∑ j, p (i, j)) :=
  ⟨fun i => hN.sum_snd hp i⟩

/-- **No-signalling**: the probabilities of the outcomes of a local measurement on the first part
do not depend on which projective measurement is performed on the second part. -/
theorem no_signalling {M₂ : ProjectiveMeasurement H₂ κ} {M₂' : ProjectiveMeasurement H₂ κ'}
    {N : ProjectiveMeasurement (H₁ ⊗[ℂ] H₂) (ι × κ)}
    {N' : ProjectiveMeasurement (H₁ ⊗[ℂ] H₂) (ι × κ')}
    (hN : IsJointLocalMeasurement M₁ M₂ N) (hN' : IsJointLocalMeasurement M₁ M₂' N')
    {p : ι × κ → ℝ} {p' : ι × κ' → ℝ} (hp : IsBornDistribution N ψ p)
    (hp' : IsBornDistribution N' ψ p') (i : ι) : ∑ j, p (i, j) = ∑ j, p' (i, j) := by
  rw [hN.sum_snd hp, hN'.sum_snd hp']

end PhysicsMath.QuantumMechanics.Composite
