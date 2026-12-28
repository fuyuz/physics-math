module

public import PhysicsMath.CondensedMatter.Superconductivity.BCS.Pairs
public import PhysicsMath.CondensedMatter.Superconductivity.BCS.Thermal
public import PhysicsMath.CondensedMatter.Superconductivity.GaugeInvariance

/-!
# The mean-field Hamiltonian

For a complex number `Δ` the **mean-field Hamiltonian** is

`H_Δ = ∑ ξ_k (n_{k↑} + n_{k↓}) - (Δ̄ B + Δ B*) + |Δ|²/G`.

It is quadratic in the electron operators, and it bounds the exact Hamiltonian from above:
`H_Δ - H = G (B - Δ/G)* (B - Δ/G) ≥ 0`. Hence at every temperature and for every `Δ` the free
energy of the pairing Hamiltonian is at most that of `H_Δ`.

`Δ` is the order parameter of the theory of Ginzburg and Landau. Rotating all electrons by the
phase `e^{iθ}` turns `H_Δ` into `H_{e^{2iθ}Δ}`: the order parameter has twice the charge of an
electron.

## Physical assumptions
- The pairing Hamiltonian is an input that describes the system (see `Pairs.lean`).
- Thermal equilibrium at the temperature `T = 1/β` is the Gibbs state (`k_B = 1`); it has the
  smallest free energy of all states (`QuantumMechanics/Entropy/Gibbs.lean`).

## What is not proved
Only an **upper bound** on the free energy is proved here. That the smallest mean-field free energy
is exact in the limit of many pairs of states (Bogoliubov, Zubarev and Tserkovnikov; Mühlschlegel)
is not proved; the one exception is the ground state for equal energies `ξ_k`
(`EqualEnergies.lean`). No spatial variation of `Δ`; the comparison with Ginzburg and Landau concerns
constant phases only.

## Main results
- `meanFieldHamiltonian_sub_pairingHamiltonian`
- `thermalFreeEnergy_pairing_le_meanField`
- `phaseRotation_conj_meanFieldHamiltonian`, `phaseRotation_conj_meanFieldHamiltonian_gauge`

## References
- J. Bardeen, L. N. Cooper, J. R. Schrieffer, *Theory of superconductivity*, Phys. Rev. **108**
  (1957) 1175
- M. Tinkham, *Introduction to Superconductivity*, ch. 3
-/

@[expose] public section

open Matrix Complex
open scoped ComplexOrder ComplexConjugate

namespace PhysicsMath.CondensedMatter.Superconductivity.BCS

variable {n : ℕ} {ξ : Fin n → ℝ} {G β : ℝ} {Δ : ℂ}

/-- The **mean-field Hamiltonian** `∑ ξ_k (n_{k↑} + n_{k↓}) - (Δ̄ B + Δ B*) + |Δ|²/G`. -/
noncomputable def meanFieldHamiltonian (ξ : Fin n → ℝ) (G : ℝ) (Δ : ℂ) : FockOp n :=
  kineticHamiltonian ξ - (conj Δ • totalPairOp n + Δ • star (totalPairOp n))
    + ((normSq Δ / G : ℝ) : ℂ) • 1

theorem isHermitian_meanFieldHamiltonian (ξ : Fin n → ℝ) (G : ℝ) (Δ : ℂ) :
    (meanFieldHamiltonian ξ G Δ).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [← star_eq_conjTranspose]
  simp only [meanFieldHamiltonian, star_add, star_sub, star_smul, star_star, star_one,
    star_kineticHamiltonian, Complex.star_def, conj_conj, conj_ofReal]
  rw [add_comm (Δ • _)]

/-- **The mean-field Hamiltonian lies above the exact one**:
`H_Δ - H = G (B - Δ/G)* (B - Δ/G)`. -/
theorem meanFieldHamiltonian_sub_pairingHamiltonian (hG : G ≠ 0) (ξ : Fin n → ℝ) (Δ : ℂ) :
    meanFieldHamiltonian ξ G Δ - pairingHamiltonian ξ G
      = (G : ℂ) • (star (totalPairOp n - (Δ / G) • 1) * (totalPairOp n - (Δ / G) • 1)) := by
  have hG' : (G : ℂ) ≠ 0 := ofReal_ne_zero.2 hG
  simp only [meanFieldHamiltonian, pairingHamiltonian, star_sub, star_smul, star_one, sub_mul,
    mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub, smul_smul,
    Complex.star_def, map_div₀, conj_ofReal]
  rw [mul_div_cancel₀ _ hG', mul_div_cancel₀ _ hG']
  have h : (G : ℂ) * (Δ / G * (conj Δ / G)) = ((normSq Δ / G : ℝ) : ℂ) := by
    rw [ofReal_div, ← mul_conj]
    field_simp
  rw [h]
  abel

theorem posSemidef_meanField_sub_pairing (hG : 0 < G) (ξ : Fin n → ℝ) (Δ : ℂ) :
    (meanFieldHamiltonian ξ G Δ - pairingHamiltonian ξ G).PosSemidef := by
  rw [meanFieldHamiltonian_sub_pairingHamiltonian hG.ne', star_eq_conjTranspose]
  exact (posSemidef_conjTranspose_mul_self _).smul (zero_le_real.2 hG.le)

/-- **The mean-field free energy is an upper bound**: at every positive temperature and for every
`Δ`, the free energy of the pairing Hamiltonian is at most that of `H_Δ`. -/
theorem thermalFreeEnergy_pairing_le_meanField (hG : 0 < G) (hβ : 0 < β) (ξ : Fin n → ℝ) (Δ : ℂ) :
    thermalFreeEnergy (pairingHamiltonian ξ G) (isHermitian_pairingHamiltonian ξ G) β
      ≤ thermalFreeEnergy (meanFieldHamiltonian ξ G Δ)
        (isHermitian_meanFieldHamiltonian ξ G Δ) β :=
  thermalFreeEnergy_le_of_posSemidef _ _ (posSemidef_meanField_sub_pairing hG ξ Δ) hβ

/-! ### The charge of the order parameter -/

/-- **The order parameter has the charge of two electrons**: rotating all electrons by the phase
`e^{iθ}` turns `H_Δ` into `H_{e^{2iθ}Δ}`. -/
theorem phaseRotation_conj_meanFieldHamiltonian (θ : ℝ) (ξ : Fin n → ℝ) (G : ℝ) (Δ : ℂ) :
    phaseRotation n θ * meanFieldHamiltonian ξ G Δ * star (phaseRotation n θ)
      = meanFieldHamiltonian ξ G (Complex.exp (2 * θ * I) * Δ) := by
  have h1 := Unitary.mul_star_self_of_mem (phaseRotation_mem_unitary (n := n) θ)
  have hB := phaseRotation_conj_totalPairOp (n := n) θ
  have hn : normSq (Complex.exp (2 * θ * I) * Δ) = normSq Δ := by
    have : (2 : ℂ) * θ * I = ((2 * θ : ℝ) : ℂ) * I := by push_cast; ring
    rw [normSq_mul, this, normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow, one_mul]
  have hc : conj (Complex.exp (2 * θ * I)) = Complex.exp (-(2 * θ * I)) := by
    rw [← Complex.exp_conj, map_mul, map_mul, conj_ofReal, conj_I, map_ofNat, mul_neg]
  have hc' : conj (Complex.exp (-(2 * θ * I))) = Complex.exp (2 * θ * I) := by
    rw [← hc, conj_conj]
  rw [meanFieldHamiltonian, meanFieldHamiltonian, hn]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, h1,
    phaseRotation_conj_kineticHamiltonian, phaseRotation_conj_star, hB, star_smul,
    Complex.star_def, smul_smul, map_mul, hc, hc']
  rw [mul_comm (conj Δ), mul_comm Δ]

/-- **The charge `q = 2e` of the Ginzburg–Landau theory.** If the charge `q` of the order parameter
is twice the charge `e` of an electron, then the gauge transformation with a constant `χ`, which
multiplies the electron states by `exp (ieχ/ħ)`, multiplies `Δ` by the factor `exp (iqχ/ħ)` of
`gaugeOrder`. -/
theorem phaseRotation_conj_meanFieldHamiltonian_gauge {M : Material} {e : ℝ} (hq : M.q = 2 * e)
    (χ : ℝ) (x : PhysicsMath.Electromagnetism.Electrostatics.Space) (ξ : Fin n → ℝ) (G : ℝ)
    (Δ : ℂ) :
    phaseRotation n (e * χ / M.ħ) * meanFieldHamiltonian ξ G Δ
        * star (phaseRotation n (e * χ / M.ħ))
      = meanFieldHamiltonian ξ G (gaugeOrder M (fun _ => χ) (fun _ => Δ) x) := by
  rw [phaseRotation_conj_meanFieldHamiltonian, gaugeOrder, gaugeFactor, hq]
  congr 3
  push_cast
  ring

end PhysicsMath.CondensedMatter.Superconductivity.BCS
