module

public import PhysicsMath.QuantumMechanics.HarmonicOscillator.Moments

/-!
# The transmon

For `E_J ≫ E_C` the box of Cooper pairs is a weakly anharmonic oscillator in the phase `φ`:
`H = 4E_C n² - E_J cos φ` with `n = -i d/dφ`, and `cos φ` is expanded up to `φ⁴`:
`H₄ = -E_J + 4E_C n² + E_J φ²/2 - E_J φ⁴/24`.

## Physical assumptions
- The expansion of `cos φ` up to `φ⁴`, the phase taken as a variable on the whole line, and first
  order perturbation theory in the `φ⁴` term. `E_C` and `E_J` are inputs.

## Main results
- `inner_transmonHamiltonian`, `transmonLevel_eq`: the levels
  `E_m = -E_J + √(8E_C E_J) (m + 1/2) - (E_C/12)(6m² + 6m + 3)`
- `transmonLevel_anharmonicity`: `E₂ - 2E₁ + E₀ = -E_C`

## Not covered
The error of the expansion, and the dependence on the gate charge.

## References
- J. Koch and others, *Charge-insensitive qubit design derived from the Cooper pair box*, Phys. Rev.
  A **76**, 042319 (2007), doi 10.1103/PhysRevA.76.042319
-/

@[expose] public section

open SchwartzMap
open scoped InnerProductSpace
open PhysicsMath.QuantumMechanics.HarmonicOscillator

namespace PhysicsMath.CondensedMatter.JosephsonCircuits

/-- The oscillator of the phase: mass `1/(8E_C)` and frequency `√(8E_C E_J)`, with `ħ = 1`. -/
noncomputable def phaseOscillator {EC EJ : ℝ} (hC : 0 < EC) (hJ : 0 < EJ) : Oscillator where
  mass := 1 / (8 * EC)
  freq := √(8 * EC * EJ)
  hbar := 1
  mass_pos := by positivity
  freq_pos := Real.sqrt_pos.2 (by positivity)
  hbar_pos := one_pos

/-- The Hamiltonian `H₄`, with `cos φ` expanded up to `φ⁴`. -/
noncomputable def transmonHamiltonian {EC EJ : ℝ} (hC : 0 < EC) (hJ : 0 < EJ) :
    𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ) :=
  hamiltonianOp (phaseOscillator hC hJ) - (EJ : ℂ) • LinearMap.id
    - (EJ / 24 : ℂ) • (positionOp ∘ₗ positionOp ∘ₗ positionOp ∘ₗ positionOp)

/-- The level `E_m` in first order: the expectation value of `H₄` in the `m`-th state of the
harmonic part. -/
noncomputable def transmonLevel {EC EJ : ℝ} (hC : 0 < EC) (hJ : 0 < EJ) (m : ℕ) : ℝ :=
  (⟪toL2 (eigenfunction (phaseOscillator hC hJ) m),
    toL2 (transmonHamiltonian hC hJ (eigenfunction (phaseOscillator hC hJ) m))⟫_ℂ).re

/-- The expectation value of `H₄`. -/
theorem inner_transmonHamiltonian {EC EJ : ℝ} (hC : 0 < EC) (hJ : 0 < EJ) (m : ℕ) :
    ⟪toL2 (eigenfunction (phaseOscillator hC hJ) m),
        toL2 (transmonHamiltonian hC hJ (eigenfunction (phaseOscillator hC hJ) m))⟫_ℂ
      = (-EJ + √(8 * EC * EJ) * (m + 1 / 2) - EC / 12 * (6 * m ^ 2 + 6 * m + 3) : ℝ) := by
  set o := phaseOscillator hC hJ with ho
  have hn : ⟪toL2 (eigenfunction o m), toL2 (eigenfunction o m)⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_toL2_eigenfunction]
    simp
  have h4 : ⟪toL2 (eigenfunction o m),
        toL2 (positionOp (positionOp (positionOp (positionOp (eigenfunction o m)))))⟫_ℂ
      = (o.length ^ 4 * (6 * m ^ 2 + 6 * m + 3) / 4 : ℝ) := by
    rw [← inner_positionOp, ← inner_positionOp, inner_self_eq_norm_sq_to_K,
      ← norm_sq_positionOp_positionOp_eigenfunction]
    norm_cast
  have hl : o.length ^ 4 = 8 * EC / EJ := by
    have h : o.length ^ 2 = 1 / (1 / (8 * EC) * √(8 * EC * EJ)) := o.length_sq
    have hr : √(8 * EC * EJ) ^ 2 = 8 * EC * EJ := Real.sq_sqrt (by positivity)
    have hr0 : √(8 * EC * EJ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    rw [show o.length ^ 4 = (o.length ^ 2) ^ 2 by ring, h]
    field_simp
    linear_combination -hr
  have he : energy o m = √(8 * EC * EJ) * (m + 1 / 2) := by
    simp only [energy, ho, phaseOscillator, one_mul]
  have key : transmonHamiltonian hC hJ (eigenfunction o m)
      = (energy o m : ℂ) • eigenfunction o m - (EJ : ℂ) • eigenfunction o m
        - (EJ / 24 : ℂ)
          • positionOp (positionOp (positionOp (positionOp (eigenfunction o m)))) := by
    simp only [transmonHamiltonian, ← ho, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, LinearMap.comp_apply, hamiltonianOp_eigenfunction]
  rw [key]
  simp only [map_sub, map_smul, inner_sub_right, inner_smul_right, hn, h4, he, hl]
  push_cast
  have hJ' : (EJ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hJ.ne'
  field_simp
  ring

/-- **The levels of the transmon.** -/
theorem transmonLevel_eq {EC EJ : ℝ} (hC : 0 < EC) (hJ : 0 < EJ) (m : ℕ) :
    transmonLevel hC hJ m
      = -EJ + √(8 * EC * EJ) * (m + 1 / 2) - EC / 12 * (6 * m ^ 2 + 6 * m + 3) := by
  rw [transmonLevel, inner_transmonHamiltonian, Complex.ofReal_re]

/-- **The anharmonicity** is `-E_C`: the second transition is lower than the first one. -/
theorem transmonLevel_anharmonicity {EC EJ : ℝ} (hC : 0 < EC) (hJ : 0 < EJ) :
    transmonLevel hC hJ 2 - 2 * transmonLevel hC hJ 1 + transmonLevel hC hJ 0 = -EC := by
  simp only [transmonLevel_eq]
  push_cast
  ring

end PhysicsMath.CondensedMatter.JosephsonCircuits
