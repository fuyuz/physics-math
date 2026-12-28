module

public import PhysicsMath.CondensedMatter.Superconductivity.BCS.MeanField
public import PhysicsMath.QuantumMechanics.Entropy.GibbsMatrix

/-!
# The mean-field free energy bounds the exact one

The mean-field Hamiltonian `H_Δ` lies above the pairing Hamiltonian (`MeanField.lean`). Hence at
every temperature and for every `Δ` the free energy of the pairing Hamiltonian is at most that of
`H_Δ`.

## Physical assumptions
- The pairing Hamiltonian is an input that describes the system (see `Pairs.lean`).
- Thermal equilibrium at the temperature `T = 1/β` is the Gibbs state (`k_B = 1`); it has the
  smallest free energy of all states (`QuantumMechanics/Entropy/GibbsMatrix.lean`).

## What is not proved
Only an **upper bound** on the free energy is proved here. That the smallest mean-field free energy
is exact in the limit of many pairs of states (Bogoliubov, Zubarev and Tserkovnikov; Mühlschlegel)
is not proved; the one exception is the ground state for equal energies `ξ_k`
(`EqualEnergies.lean`).

## Main results
- `thermalFreeEnergy_pairing_le_meanField`

## References
- J. Bardeen, L. N. Cooper, J. R. Schrieffer, *Theory of superconductivity*, Phys. Rev. **108**
  (1957) 1175
- M. Tinkham, *Introduction to Superconductivity*, ch. 3
-/

@[expose] public section

open PhysicsMath.QuantumMechanics.Entropy

namespace PhysicsMath.CondensedMatter.Superconductivity.BCS

variable {n : ℕ} {G β : ℝ}

/-- **The mean-field free energy is an upper bound**: at every positive temperature and for every
`Δ`, the free energy of the pairing Hamiltonian is at most that of `H_Δ`. -/
theorem thermalFreeEnergy_pairing_le_meanField (hG : 0 < G) (hβ : 0 < β) (ξ : Fin n → ℝ) (Δ : ℂ) :
    thermalFreeEnergy (pairingHamiltonian ξ G) (isHermitian_pairingHamiltonian ξ G) β
      ≤ thermalFreeEnergy (meanFieldHamiltonian ξ G Δ)
        (isHermitian_meanFieldHamiltonian ξ G Δ) β :=
  thermalFreeEnergy_le_of_posSemidef _ _ (posSemidef_meanField_sub_pairing hG ξ Δ) hβ

end PhysicsMath.CondensedMatter.Superconductivity.BCS
