module

public import PhysicsMath.QuantumMechanics.Entropy.Landauer

/-!
# The work needed to measure, to use the information and to erase it

A system `S` and a memory `M` do not interact before and after a process. The nonequilibrium free
energy `F(ρ) = Tr (H ρ) - S(ρ) / β` of the two together is then
`F(ρ_S) + F(ρ_M) + I(S:M) / β`, where `I(S:M)` is their mutual information. In a process that starts
uncorrelated with a heat bath in its Gibbs state and is unitary in total, the mean work is at least
the change of `F`. This gives a lower bound for the work of a measurement, of feedback and of the
erasure of the memory, and over a whole cycle the information terms cancel.

## Physical assumptions
No postulate is added. A *process* (`processWork`) consists of a finite heat bath in its Gibbs
state, not correlated with the system, and a unitary evolution of the two together. The interaction
is switched off before and after, so the energy of the whole is the sum of the two energies. A
sequence of processes uses a **fresh bath** for every step: the old bath is discarded with its
correlations.

## Restriction
Finite dimensions. A measurement is here a process on `S ⊗ M` that correlates the two; no outcome is
selected, and `ρ_M` is the average over the outcomes.

## Main definitions
- `bareHamiltonian`: `H_A ⊗ 1 + 1 ⊗ H_B`
- `processState`, `processWork`: the final state of the system and the work

## Main results
- `freeEnergy_bareHamiltonian`: `F(ρ_AB) = F(ρ_A) + F(ρ_B) + I(A:B) / β`
- `processWork_eq`: `W = ΔF + (I(system:bath) + D(bath‖Gibbs)) / β`
- `freeEnergy_sub_le_processWork`: `W ≥ ΔF`
- `measurement_work_ge`: `W ≥ ΔF_S + ΔF_M + I / β`
- `feedback_work_ge`: `W ≥ ΔF_S - (I - I') / β`, if the state of the memory does not change
- `erasure_work_ge`: `W ≥ ΔF_M`
- `cycle_work_ge`, `cycle_work_nonneg`: the total work of measurement, feedback and erasure in a
  cycle is at least `I' / β ≥ 0`, where `I'` is the correlation that the feedback left unused

## References
- T. Sagawa, M. Ueda, *Minimal energy cost for thermodynamic information processing: measurement
  and information erasure*, Phys. Rev. Lett. **102**, 250602 (2009)
- J. M. R. Parrondo, J. M. Horowitz, T. Sagawa, *Thermodynamics of information*, Nature Physics
  **11**, 131 (2015)
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct ComplexOrder
open Real InnerProductSpace

namespace PhysicsMath.QuantumMechanics.InformationThermodynamics

open Foundations Composite MixedStates MixedStates.DensityOperator Entropy
  StatisticalMechanics.Canonical

variable {X Y B : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
  [CompleteSpace X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]
  [CompleteSpace Y]
variable [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
  [CompleteSpace B] [Nontrivial B]

/-! ### Systems that do not interact -/

/-- The Hamiltonian `H_A ⊗ 1 + 1 ⊗ H_B` of two systems that do not interact. -/
noncomputable def bareHamiltonian (HamX : Observable X) (HamY : Observable Y) :
    Observable (X ⊗[ℂ] Y) :=
  ⟨(HamX : X →L[ℂ] X).rTensor Y + (HamY : Y →L[ℂ] Y).lTensor X, by
    refine IsSelfAdjoint.add ?_ ?_
    · rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_rTensor,
        ContinuousLinearMap.isSelfAdjoint_iff'.mp HamX.2]
    · rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_lTensor,
        ContinuousLinearMap.isSelfAdjoint_iff'.mp HamY.2]⟩

/-- The mean energy is the sum of the mean energies of the parts. -/
theorem expectation_bareHamiltonian (HamX : Observable X) (HamY : Observable Y)
    (ρ : DensityOperator (X ⊗[ℂ] Y)) :
    ρ.expectation (bareHamiltonian HamX HamY : X ⊗[ℂ] Y →L[ℂ] X ⊗[ℂ] Y)
      = ρ.reducedFst.expectation (HamX : X →L[ℂ] X)
        + ρ.reducedSnd.expectation (HamY : Y →L[ℂ] Y) := by
  rw [DensityOperator.expectation, DensityOperator.expectation, DensityOperator.expectation,
    tr_reducedFst_mul, tr_reducedSnd_mul, ← Complex.add_re]
  simp [bareHamiltonian, tr, mul_add]

/-- **The free energy of two systems that do not interact**:
`F(ρ) = F(ρ_A) + F(ρ_B) + I(A:B) / β`. The correlation is a resource of work. -/
theorem freeEnergy_bareHamiltonian (HamX : Observable X) (HamY : Observable Y) (β : ℝ)
    (ρ : DensityOperator (X ⊗[ℂ] Y)) :
    freeEnergy (bareHamiltonian HamX HamY) β ρ
      = freeEnergy HamX β ρ.reducedFst + freeEnergy HamY β ρ.reducedSnd
        + mutualInformation ρ / β := by
  rw [freeEnergy, freeEnergy, freeEnergy, expectation_bareHamiltonian, mutualInformation]
  ring

/-! ### A process with a heat bath -/

variable (HamX HamX' : Observable X) (HamB : Observable B) (β : ℝ) (ρ : DensityOperator X)
  (U : X ⊗[ℂ] B ≃ₗᵢ[ℂ] X ⊗[ℂ] B)

/-- The state of the system after it has evolved together with a bath that started in its Gibbs
state: the reduced state of `U (ρ ⊗ Gibbs) U†`. -/
noncomputable def processState : DensityOperator X :=
  (landauerState HamB β ρ U).reducedFst

/-- The mean work of the process: the change of the mean energy of the system, with the Hamiltonian
`H` before and `H'` after, plus the heat taken up by the bath. -/
noncomputable def processWork : ℝ :=
  (processState HamB β ρ U).expectation (HamX' : X →L[ℂ] X)
    - ρ.expectation (HamX : X →L[ℂ] X) + heat HamB β ρ U

/-- The work of the process is the change of the energy of system and bath together. -/
theorem processWork_eq_total :
    processWork HamX HamX' HamB β ρ U
      = (landauerState HamB β ρ U).expectation
          (bareHamiltonian HamX' HamB : X ⊗[ℂ] B →L[ℂ] X ⊗[ℂ] B)
        - (tprod ρ (gibbsState HamB β)).expectation
          (bareHamiltonian HamX HamB : X ⊗[ℂ] B →L[ℂ] X ⊗[ℂ] B) := by
  rw [expectation_bareHamiltonian, expectation_bareHamiltonian, reducedFst_tprod,
    reducedSnd_tprod, processWork, processState, heat]
  ring

/-- **The work and the free energy**: `W = ΔF + (I(system:bath) + D(bath‖Gibbs)) / β`. -/
theorem processWork_eq (hβ : β ≠ 0) :
    processWork HamX HamX' HamB β ρ U
      = freeEnergy HamX' β (processState HamB β ρ U) - freeEnergy HamX β ρ
        + (mutualInformation (landauerState HamB β ρ U)
          + relativeEntropy (landauerState HamB β ρ U).reducedSnd (gibbsState HamB β)) / β := by
  have h := beta_mul_heat_eq HamB β ρ U
  have hQ : heat HamB β ρ U
      = (vonNeumannEntropy ρ - vonNeumannEntropy (processState HamB β ρ U)
        + mutualInformation (landauerState HamB β ρ U)
        + relativeEntropy (landauerState HamB β ρ U).reducedSnd (gibbsState HamB β)) / β := by
    rw [eq_div_iff hβ, mul_comm, h, processState]
  rw [processWork, hQ, freeEnergy, freeEnergy]
  ring

/-- **Second law** for a process with a bath, from any initial state: `W ≥ ΔF`. -/
theorem freeEnergy_sub_le_processWork (hβ : 0 < β) :
    freeEnergy HamX' β (processState HamB β ρ U) - freeEnergy HamX β ρ
      ≤ processWork HamX HamX' HamB β ρ U := by
  rw [processWork_eq HamX HamX' HamB β ρ U hβ.ne']
  exact le_add_of_nonneg_right (div_nonneg (add_nonneg (mutualInformation_nonneg _)
    (relativeEntropy_nonneg (supportedOn_gibbsState _ _ _))) hβ.le)

/-! ### Measurement, feedback and erasure -/

section Memory

variable (HamS HamS' : Observable X) (HamM HamM' : Observable Y) (HamB : Observable B) (β : ℝ)

/-- **The work of a measurement**, a process that starts with system and memory uncorrelated:
`W ≥ ΔF_S + ΔF_M + I / β`, where `I` is the mutual information that it creates. -/
theorem measurement_work_ge (hβ : 0 < β) (ρS : DensityOperator X) (ρM : DensityOperator Y)
    (U : (X ⊗[ℂ] Y) ⊗[ℂ] B ≃ₗᵢ[ℂ] (X ⊗[ℂ] Y) ⊗[ℂ] B) :
    (freeEnergy HamS' β (processState HamB β (tprod ρS ρM) U).reducedFst - freeEnergy HamS β ρS)
      + (freeEnergy HamM' β (processState HamB β (tprod ρS ρM) U).reducedSnd
        - freeEnergy HamM β ρM)
      + mutualInformation (processState HamB β (tprod ρS ρM) U) / β
      ≤ processWork (bareHamiltonian HamS HamM) (bareHamiltonian HamS' HamM') HamB β
          (tprod ρS ρM) U := by
  have h := freeEnergy_sub_le_processWork (bareHamiltonian HamS HamM)
    (bareHamiltonian HamS' HamM') HamB β (tprod ρS ρM) U hβ
  have h0 : mutualInformation (tprod ρS ρM) = 0 := by
    rw [mutualInformation_eq_zero_iff, reducedFst_tprod, reducedSnd_tprod]
  rw [freeEnergy_bareHamiltonian, freeEnergy_bareHamiltonian, reducedFst_tprod, reducedSnd_tprod,
    h0, zero_div, add_zero] at h
  linarith

/-- **The work of feedback**, a process on system and memory that leaves the state of the memory
unchanged: `W ≥ ΔF_S - (I - I') / β`, where `I` and `I'` are the mutual information before and
after. The work falls below `ΔF_S` at most by the information that is used up. -/
theorem feedback_work_ge (hβ : 0 < β) (ρ : DensityOperator (X ⊗[ℂ] Y))
    (U : (X ⊗[ℂ] Y) ⊗[ℂ] B ≃ₗᵢ[ℂ] (X ⊗[ℂ] Y) ⊗[ℂ] B)
    (hM : (processState HamB β ρ U).reducedSnd = ρ.reducedSnd) :
    (freeEnergy HamS' β (processState HamB β ρ U).reducedFst - freeEnergy HamS β ρ.reducedFst)
      - (mutualInformation ρ - mutualInformation (processState HamB β ρ U)) / β
      ≤ processWork (bareHamiltonian HamS HamM) (bareHamiltonian HamS' HamM) HamB β ρ U := by
  have h := freeEnergy_sub_le_processWork (bareHamiltonian HamS HamM)
    (bareHamiltonian HamS' HamM) HamB β ρ U hβ
  rw [freeEnergy_bareHamiltonian, freeEnergy_bareHamiltonian, hM] at h
  rw [sub_div]
  linarith

/-- **The work of erasure**, a process on the memory alone: `W ≥ ΔF_M`. If it returns the memory to
the state it had before a measurement, `ΔF_M` is minus the change of `F_M` in that measurement. -/
theorem erasure_work_ge (hβ : 0 < β) (ρM : DensityOperator Y) (U : Y ⊗[ℂ] B ≃ₗᵢ[ℂ] Y ⊗[ℂ] B) :
    freeEnergy HamM' β (processState HamB β ρM U) - freeEnergy HamM β ρM
      ≤ processWork HamM HamM' HamB β ρM U :=
  freeEnergy_sub_le_processWork HamM HamM' HamB β ρM U hβ

/-- **A complete cycle** of measurement (`U₁`), feedback (`U₂`) and erasure (`U₃`), each with a
fresh bath. `σ₁` is the state of system and memory after the measurement and `σ₂` after the
feedback. At the end the system and the memory have their initial states and Hamiltonians again.
Then the total work is at least `I(σ₂) / β`: the information terms of measurement and feedback cancel
except for the unused correlation. The feedback may change the state of the memory: the erasure
pays for that. -/
theorem cycle_work_ge (hβ : 0 < β) (ρS : DensityOperator X) (ρM : DensityOperator Y)
    (HamB₁ HamB₂ HamB₃ : Observable B)
    (U₁ U₂ : (X ⊗[ℂ] Y) ⊗[ℂ] B ≃ₗᵢ[ℂ] (X ⊗[ℂ] Y) ⊗[ℂ] B) (U₃ : Y ⊗[ℂ] B ≃ₗᵢ[ℂ] Y ⊗[ℂ] B)
    (σ₁ σ₂ : DensityOperator (X ⊗[ℂ] Y))
    (h₁ : σ₁ = processState HamB₁ β (tprod ρS ρM) U₁)
    (h₂ : σ₂ = processState HamB₂ β σ₁ U₂)
    (hS : σ₂.reducedFst = ρS) (hE : processState HamB₃ β σ₂.reducedSnd U₃ = ρM) :
    mutualInformation σ₂ / β
      ≤ processWork (bareHamiltonian HamS HamM) (bareHamiltonian HamS' HamM') HamB₁ β
            (tprod ρS ρM) U₁
        + processWork (bareHamiltonian HamS' HamM') (bareHamiltonian HamS HamM') HamB₂ β σ₁ U₂
        + processWork HamM' HamM HamB₃ β σ₂.reducedSnd U₃ := by
  have e₁ := measurement_work_ge HamS HamS' HamM HamM' HamB₁ β hβ ρS ρM U₁
  have e₂ := freeEnergy_sub_le_processWork (bareHamiltonian HamS' HamM')
    (bareHamiltonian HamS HamM') HamB₂ β σ₁ U₂ hβ
  have e₃ := erasure_work_ge HamM' HamM HamB₃ β hβ σ₂.reducedSnd U₃
  rw [← h₁] at e₁
  rw [← h₂, freeEnergy_bareHamiltonian, freeEnergy_bareHamiltonian, hS] at e₂
  rw [hE] at e₃
  linarith

/-- **No net gain**: over a complete cycle of measurement, feedback and erasure the total work is
nonnegative. -/
theorem cycle_work_nonneg (hβ : 0 < β) (ρS : DensityOperator X) (ρM : DensityOperator Y)
    (HamB₁ HamB₂ HamB₃ : Observable B)
    (U₁ U₂ : (X ⊗[ℂ] Y) ⊗[ℂ] B ≃ₗᵢ[ℂ] (X ⊗[ℂ] Y) ⊗[ℂ] B) (U₃ : Y ⊗[ℂ] B ≃ₗᵢ[ℂ] Y ⊗[ℂ] B)
    (σ₁ σ₂ : DensityOperator (X ⊗[ℂ] Y))
    (h₁ : σ₁ = processState HamB₁ β (tprod ρS ρM) U₁)
    (h₂ : σ₂ = processState HamB₂ β σ₁ U₂)
    (hS : σ₂.reducedFst = ρS) (hE : processState HamB₃ β σ₂.reducedSnd U₃ = ρM) :
    0 ≤ processWork (bareHamiltonian HamS HamM) (bareHamiltonian HamS' HamM') HamB₁ β
            (tprod ρS ρM) U₁
        + processWork (bareHamiltonian HamS' HamM') (bareHamiltonian HamS HamM') HamB₂ β σ₁ U₂
        + processWork HamM' HamM HamB₃ β σ₂.reducedSnd U₃ :=
  le_trans (div_nonneg (mutualInformation_nonneg _) hβ.le)
    (cycle_work_ge HamS HamS' HamM HamM' β hβ ρS ρM HamB₁ HamB₂ HamB₃ U₁ U₂ U₃ σ₁ σ₂ h₁ h₂
      hS hE)

end Memory

end PhysicsMath.QuantumMechanics.InformationThermodynamics
