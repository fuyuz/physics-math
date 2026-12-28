module

public import PhysicsMath.QuantumMechanics.Entropy.Gibbs

/-!
# The second law for a driven isolated system

A system starts in the Gibbs state of the Hamiltonian `H`. The Hamiltonian is then changed, ending
as `H'`, while the system is isolated, so that its state changes by a unitary operator `U`. The
mean work done on it is the change of the mean energy. It is at least the free energy difference,
and the excess is `D(ρ'‖Gibbs') / β`.

The unitary `U` is arbitrary: the driving protocol, that is, the time-dependent Hamiltonian that
produces `U`, does not enter. Consequently these results say nothing about how fast a protocol may
be, or about whether or how fast a system reaches equilibrium. That the change of the energy of an
isolated system is the work done on it is the definition of work used here; no heat is exchanged.

## Restriction: finite dimensions
The Hilbert space is finite-dimensional.

## Main definitions
- `meanWork Ham Ham' β U`: `Tr (ρ' H') - Tr (ρ H)`

## Main results
- `meanWork_eq`: `W = ΔF + D(ρ'‖Gibbs') / β`
- `freeEnergy_sub_le_meanWork`: **`ΔF ≤ W`** for `β > 0`

## References
- W. Pusz, S. L. Woronowicz, *Passive states and KMS states for general quantum systems*,
  Commun. Math. Phys. **58**, 273 (1978)
- H. Tasaki, *Jarzynski relations for quantum systems and some applications*, arXiv:cond-mat/0009244
- S. Deffner, E. Lutz, *Generalized Clausius inequality for nonequilibrium quantum processes*,
  Phys. Rev. Lett. **105**, 170402 (2010)
-/

@[expose] public section

namespace PhysicsMath.QuantumMechanics.Entropy

open Foundations MixedStates MixedStates.DensityOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H] [Nontrivial H]
variable (Ham Ham' : Observable H) (β : ℝ) (U : H ≃ₗᵢ[ℂ] H)

/-- The mean work on a system that starts in the Gibbs state of `H`, evolves with `U` and ends with
the Hamiltonian `H'`: the change of its mean energy. -/
noncomputable def meanWork : ℝ :=
  (unitaryTransform U (gibbsState Ham β)).expectation (Ham' : H →L[ℂ] H)
    - (gibbsState Ham β).expectation (Ham : H →L[ℂ] H)

/-- **The mean work is the free energy difference plus `D(ρ'‖Gibbs') / β`.** -/
theorem meanWork_eq (hβ : β ≠ 0) :
    meanWork Ham Ham' β U
      = freeEnergy Ham' β (gibbsState Ham' β) - freeEnergy Ham β (gibbsState Ham β)
        + relativeEntropy (unitaryTransform U (gibbsState Ham β)) (gibbsState Ham' β) / β := by
  rw [← freeEnergy_sub_freeEnergy_gibbsState Ham' β hβ, meanWork, freeEnergy, freeEnergy,
    freeEnergy, vonNeumannEntropy_unitaryTransform]
  ring

/-- **Second law**: at positive temperature, the mean work is at least the free energy
difference. -/
theorem freeEnergy_sub_le_meanWork (hβ : 0 < β) :
    freeEnergy Ham' β (gibbsState Ham' β) - freeEnergy Ham β (gibbsState Ham β)
      ≤ meanWork Ham Ham' β U := by
  rw [meanWork_eq Ham Ham' β U hβ.ne']
  exact le_add_of_nonneg_right (div_nonneg
    (relativeEntropy_nonneg (supportedOn_gibbsState _ _ _)) hβ.le)

/-- With an unchanged Hamiltonian, no work can be extracted from a Gibbs state: it is
**passive**. This holds for every `β ≥ 0`. -/
theorem meanWork_nonneg_of_cycle (hβ : 0 ≤ β) : 0 ≤ meanWork Ham Ham β U := by
  rcases hβ.eq_or_lt with rfl | hβ
  · -- at infinite temperature the Gibbs state is a multiple of the identity
    have h : unitaryTransform U (gibbsState Ham 0) = gibbsState Ham 0 := by
      refine DensityOperator.ext (ContinuousLinearMap.ext fun v => ?_)
      rw [unitaryTransform_apply, gibbsState_op_eq_exp]
      simp
    rw [meanWork, h, sub_self]
  · have := freeEnergy_sub_le_meanWork Ham Ham β U hβ
    rwa [sub_self] at this

end PhysicsMath.QuantumMechanics.Entropy
