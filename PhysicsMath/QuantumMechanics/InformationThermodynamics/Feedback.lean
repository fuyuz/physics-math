module

public import PhysicsMath.QuantumMechanics.Entropy.SecondLaw
public import PhysicsMath.QuantumMechanics.InformationThermodynamics.Instrument

/-!
# The second law with quantum feedback control

A system, **including its heat bath**, starts in the Gibbs state of `H₀` at `β`, evolves with a
unitary `U` to the state `ρ`, is measured (`KrausMeasurement`), and then evolves with a unitary
`V k` that depends on the outcome `k`, ending with the Hamiltonian `H k`. The mean work done on the
system is at least the free energy difference minus `I / β`, where `I` is the information gain of
the measurement. This is the bound of Sagawa and Ueda.

## Physical assumptions
No postulate is added. The dynamics between the measurement is unitary, the initial state is the
Gibbs state, and the state after the measurement is given by the Kraus operators of the apparatus
(see `Instrument`).

## Which work
The work is the change of the mean energy of the system and bath, `∑ p k Tr (H k τ k) - Tr (H₀ ρ₀)`.
It therefore contains the energy that the system exchanges with the apparatus during the
measurement, if the Kraus operators do not commute with the Hamiltonian. The energy of the
apparatus itself, and what it costs to measure and to reset it, are not counted here; see
`MeasurementErasure`.

## Restriction
Finite dimensions: the heat bath is finite. One Kraus operator per outcome.

## Main definitions
- `measuredState`: `ρ = U ρ₀ U†`
- `finalState`: `τ k = V k ρ k (V k)†`
- `feedbackWork`, `meanFreeEnergyDiff`

## Main results
- `feedbackWork_eq`: `W = ΔF - I / β + ∑ p k D(τ k‖Gibbs k) / β`
- `meanFreeEnergyDiff_sub_le_feedbackWork`: **`W ≥ ΔF - I / β`**
- `feedbackWork_eq_iff`: equality exactly if every possible final state is a Gibbs state
- `lt_feedbackWork_of_apply_eq_zero`: the bound is strict if some post-measurement state does not
  have full rank
- `meanFreeEnergyDiff_sub_entropy_le_feedbackWork`: `W ≥ ΔF - H(p) / β`

## References
- T. Sagawa, M. Ueda, *Second law of thermodynamics with discrete quantum feedback control*,
  Phys. Rev. Lett. **100**, 080403 (2008)
- J. M. R. Parrondo, J. M. Horowitz, T. Sagawa, *Thermodynamics of information*, Nature Physics
  **11**, 131 (2015)
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder
open Real InnerProductSpace

namespace PhysicsMath.QuantumMechanics.InformationThermodynamics

open Foundations MixedStates MixedStates.DensityOperator Entropy StatisticalMechanics.Canonical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H] [Nontrivial H]
variable {μ : Type*} [Fintype μ]
variable (Ham₀ : Observable H) (Ham : μ → Observable H) (β : ℝ) (U : H ≃ₗᵢ[ℂ] H)
  (M : KrausMeasurement H μ) (V : μ → H ≃ₗᵢ[ℂ] H)

/-- The state `ρ = U ρ₀ U†` on which the measurement acts. -/
noncomputable def measuredState : DensityOperator H := unitaryTransform U (gibbsState Ham₀ β)

/-- The final state `τ k = V k ρ k (V k)†` if the outcome was `k`. -/
noncomputable def finalState (k : μ) : DensityOperator H :=
  unitaryTransform (V k) (postState M (measuredState Ham₀ β U) k)

/-- The mean work on the system: the mean change of its energy. -/
noncomputable def feedbackWork : ℝ :=
  ∑ k, prob M (measuredState Ham₀ β U) k
      * (finalState Ham₀ β U M V k).expectation (Ham k : H →L[ℂ] H)
    - (gibbsState Ham₀ β).expectation (Ham₀ : H →L[ℂ] H)

/-- The mean free energy difference `∑ p k F(Gibbs of H k) - F(Gibbs of H₀)`. -/
noncomputable def meanFreeEnergyDiff : ℝ :=
  ∑ k, prob M (measuredState Ham₀ β U) k * freeEnergy (Ham k) β (gibbsState (Ham k) β)
    - freeEnergy Ham₀ β (gibbsState Ham₀ β)

/-- **The work, the free energy and the information**:
`W = ΔF - I / β + ∑ p k D(τ k‖Gibbs k) / β`. -/
theorem feedbackWork_eq (hβ : β ≠ 0) :
    feedbackWork Ham₀ Ham β U M V
      = meanFreeEnergyDiff Ham₀ Ham β U M
        - informationGain M (measuredState Ham₀ β U) / β
        + (∑ k, prob M (measuredState Ham₀ β U) k
            * relativeEntropy (finalState Ham₀ β U M V k) (gibbsState (Ham k) β)) / β := by
  set ρ := measuredState Ham₀ β U with hρ
  have hS : vonNeumannEntropy ρ = vonNeumannEntropy (gibbsState Ham₀ β) := by
    rw [hρ, measuredState, vonNeumannEntropy_unitaryTransform]
  have hk : ∀ k, (finalState Ham₀ β U M V k).expectation (Ham k : H →L[ℂ] H)
      = freeEnergy (Ham k) β (gibbsState (Ham k) β)
        + relativeEntropy (finalState Ham₀ β U M V k) (gibbsState (Ham k) β) / β
        + vonNeumannEntropy (postState M ρ k) / β := fun k => by
    have h := freeEnergy_sub_freeEnergy_gibbsState (Ham k) β hβ (finalState Ham₀ β U M V k)
    have h' : vonNeumannEntropy (finalState Ham₀ β U M V k)
        = vonNeumannEntropy (postState M ρ k) := by
      rw [finalState, vonNeumannEntropy_unitaryTransform]
    rw [freeEnergy, h'] at h
    linarith
  have h₀ : (gibbsState Ham₀ β).expectation (Ham₀ : H →L[ℂ] H)
      = freeEnergy Ham₀ β (gibbsState Ham₀ β) + vonNeumannEntropy ρ / β := by
    rw [freeEnergy, hS]
    ring
  rw [feedbackWork, meanFreeEnergyDiff, informationGain, ← hρ, h₀]
  simp only [hk, mul_add, Finset.sum_add_distrib, ← mul_div_assoc, ← Finset.sum_div]
  ring

private theorem sum_prob_mul_relativeEntropy_nonneg :
    0 ≤ ∑ k, prob M (measuredState Ham₀ β U) k
      * relativeEntropy (finalState Ham₀ β U M V k) (gibbsState (Ham k) β) :=
  Finset.sum_nonneg fun k _ => mul_nonneg ((isDistribution_prob M _).nonneg k)
    (relativeEntropy_nonneg (supportedOn_gibbsState _ _ _))

/-- **Second law with quantum feedback**: `W ≥ ΔF - I / β`. -/
theorem meanFreeEnergyDiff_sub_le_feedbackWork (hβ : 0 < β) :
    meanFreeEnergyDiff Ham₀ Ham β U M - informationGain M (measuredState Ham₀ β U) / β
      ≤ feedbackWork Ham₀ Ham β U M V := by
  rw [feedbackWork_eq Ham₀ Ham β U M V hβ.ne']
  exact le_add_of_nonneg_right (div_nonneg
    (sum_prob_mul_relativeEntropy_nonneg Ham₀ Ham β U M V) hβ.le)

/-- Since `I ≤ H(p)`, the work is at least `ΔF - H(p) / β`, where `H(p)` is the Shannon entropy of
the outcomes. -/
theorem meanFreeEnergyDiff_sub_entropy_le_feedbackWork (hβ : 0 < β) :
    meanFreeEnergyDiff Ham₀ Ham β U M - entropy (prob M (measuredState Ham₀ β U)) / β
      ≤ feedbackWork Ham₀ Ham β U M V := by
  refine le_trans ?_ (meanFreeEnergyDiff_sub_le_feedbackWork Ham₀ Ham β U M V hβ)
  exact sub_le_sub_left
    (div_le_div_of_nonneg_right (informationGain_le_entropy_prob M _) hβ.le) _

/-- **Equality** holds exactly if every final state of an outcome of positive probability is the
Gibbs state of its Hamiltonian. -/
theorem feedbackWork_eq_iff (hβ : 0 < β) :
    feedbackWork Ham₀ Ham β U M V
        = meanFreeEnergyDiff Ham₀ Ham β U M - informationGain M (measuredState Ham₀ β U) / β
      ↔ ∀ k, 0 < prob M (measuredState Ham₀ β U) k →
          finalState Ham₀ β U M V k = gibbsState (Ham k) β := by
  have hnn : ∀ k ∈ Finset.univ, 0 ≤ prob M (measuredState Ham₀ β U) k
      * relativeEntropy (finalState Ham₀ β U M V k) (gibbsState (Ham k) β) := fun k _ =>
    mul_nonneg ((isDistribution_prob M _).nonneg k)
      (relativeEntropy_nonneg (supportedOn_gibbsState _ _ _))
  rw [feedbackWork_eq Ham₀ Ham β U M V hβ.ne', add_eq_left, div_eq_zero_iff,
    or_iff_left hβ.ne', Finset.sum_eq_zero_iff_of_nonneg hnn]
  constructor
  · intro h k hk
    exact (relativeEntropy_eq_zero_iff (supportedOn_gibbsState _ _ _)).mp
      ((mul_eq_zero.mp (h k (Finset.mem_univ k))).resolve_left hk.ne')
  · intro h k _
    rcases ((isDistribution_prob M (measuredState Ham₀ β U)).nonneg k).eq_or_lt with hk | hk
    · rw [← hk, zero_mul]
    · rw [h k hk, relativeEntropy_self, mul_zero]

/-- **The bound is strict if a post-measurement state does not have full rank**, as after a
projective measurement: a finite system in a Gibbs state at finite temperature has full rank. -/
theorem lt_feedbackWork_of_apply_eq_zero (hβ : 0 < β) {k : μ}
    (hk : 0 < prob M (measuredState Ham₀ β U) k) {v : H} (hv : v ≠ 0)
    (h0 : (postState M (measuredState Ham₀ β U) k).op v = 0) :
    meanFreeEnergyDiff Ham₀ Ham β U M - informationGain M (measuredState Ham₀ β U) / β
      < feedbackWork Ham₀ Ham β U M V := by
  refine lt_of_le_of_ne (meanFreeEnergyDiff_sub_le_feedbackWork Ham₀ Ham β U M V hβ) fun h => ?_
  have hG := (feedbackWork_eq_iff Ham₀ Ham β U M V hβ).mp h.symm k hk
  have h1 : (gibbsState (Ham k) β).op (V k v) = 0 := by
    rw [← hG, finalState, unitaryTransform_apply, LinearIsometryEquiv.symm_apply_apply, h0,
      map_zero]
  set w : H := (‖V k v‖ : ℂ)⁻¹ • V k v with hw
  have hne : V k v ≠ 0 := (V k).map_eq_zero_iff.not.mpr hv
  have hwn : ‖w‖ = 1 := by
    rw [hw, norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  have h2 : (gibbsState (Ham k) β).op w = 0 := by rw [hw, map_smul, h1, smul_zero]
  have h3 := supportedOn_gibbsState (Ham k) β (ofState ⟨w, hwn⟩) w h2
  simp only [ofState, rankOne_apply, inner_self_eq_norm_sq_to_K, hwn] at h3
  have h4 : w = 0 := by simpa using h3
  rw [h4, norm_zero] at hwn
  exact zero_ne_one hwn

/-! ### Without measurement -/

/-- Without measurement the bound is the second law `W ≥ ΔF`. -/
theorem freeEnergy_sub_le_feedbackWork_trivial (Ham' : Observable H) (hβ : 0 < β)
    (V : Unit → H ≃ₗᵢ[ℂ] H) :
    freeEnergy Ham' β (gibbsState Ham' β) - freeEnergy Ham₀ β (gibbsState Ham₀ β)
      ≤ feedbackWork Ham₀ (fun _ => Ham') β U trivialMeasurement V := by
  have h := meanFreeEnergyDiff_sub_le_feedbackWork Ham₀ (fun _ => Ham') β U trivialMeasurement V hβ
  simpa [meanFreeEnergyDiff, informationGain_trivialMeasurement, prob_trivialMeasurement] using h

end PhysicsMath.QuantumMechanics.InformationThermodynamics
