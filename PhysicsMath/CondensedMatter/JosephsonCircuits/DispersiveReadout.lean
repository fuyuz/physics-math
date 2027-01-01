module

public import PhysicsMath.Optics.QuantumOptics.JaynesCummings

/-!
# Dispersive readout of a qubit by a resonator

The energies of the model of Jaynes and Cummings far from resonance, `Δ = ω_a - ω > 0`: the
dressed energy close to `|e, n⟩` is raised by `ħ g² (n+1)/Δ`, the one close to `|g, n+1⟩` is
lowered by the same amount. So the frequency of the resonator depends on the state of the qubit.

## Physical assumptions
- The model of Jaynes and Cummings (rotating wave approximation), with the coupling `g` of the
  qubit and the resonator as an input; no losses.

## Main results
- `abs_dressedEnergy_excited_sub_le`, `abs_dressedEnergy_ground_sub_le`: error at most
  `ħ g⁴ (n+1)²/Δ³`
- `abs_resonator_frequency_excited_sub_le`, `abs_resonator_frequency_ground_sub_le`: the spacing
  of the resonator levels is `ħ (ω ± g²/Δ)`, up to `ħ g⁴ ((n+2)² + (n+1)²)/Δ³`

## References
- A. Blais, R.-S. Huang, A. Wallraff, S. M. Girvin, R. J. Schoelkopf, *Cavity quantum
  electrodynamics for superconducting electrical circuits: An architecture for quantum computation*,
  Phys. Rev. A **69**, 062320 (2004), doi 10.1103/PhysRevA.69.062320
-/

@[expose] public section

open PhysicsMath.Optics.QuantumOptics

namespace PhysicsMath.CondensedMatter.JosephsonCircuits

variable (J : JaynesCummings)

/-- The shift `½(√(Δ² + 4g²(n+1)) - Δ)` is `g² (n+1)/Δ` up to `g⁴ (n+1)²/Δ³`. -/
theorem abs_rabiShift_sub_le (hΔ : 0 < detuning J) (n : ℕ) :
    |(rabiFrequency J n - detuning J) / 2 - J.coupling ^ 2 * (n + 1) / detuning J|
      ≤ J.coupling ^ 4 * (n + 1) ^ 2 / detuning J ^ 3 := by
  set Δ := detuning J with hΔ'
  set x := J.coupling ^ 2 * (n + 1) with hx
  have hx0 : 0 ≤ x := by positivity
  set s := rabiFrequency J n with hs
  have hs2 : s ^ 2 = Δ ^ 2 + 4 * x := by
    rw [hs, rabiFrequency, Real.sq_sqrt (by positivity), hx, ← hΔ']
    ring
  have hsΔ : Δ ≤ s := by
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    nlinarith
  have hsum : 0 < s + Δ := by linarith
  have h1 : (s - Δ) / 2 = 2 * x / (s + Δ) := by
    rw [div_eq_div_iff two_ne_zero hsum.ne']
    linear_combination hs2
  have h2 : (s - Δ) / 2 - x / Δ = -(4 * x ^ 2 / (Δ * (s + Δ) ^ 2)) := by
    have e : s - Δ = 4 * x / (s + Δ) := by
      rw [eq_div_iff hsum.ne']
      linear_combination hs2
    have e4 : 4 * x ^ 2 = x * (s - Δ) * (s + Δ) := by
      rw [e]
      field_simp
    have hΔ0 : Δ ≠ 0 := hΔ.ne'
    have hs0 : s + Δ ≠ 0 := hsum.ne'
    rw [h1, e4]
    clear_value x s Δ
    field_simp
    ring
  rw [h2, abs_neg, abs_of_nonneg (by positivity),
    show J.coupling ^ 4 * ((n : ℝ) + 1) ^ 2 = x ^ 2 by rw [hx]; ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : 4 * Δ ^ 2 ≤ (s + Δ) ^ 2 := by nlinarith
  calc 4 * x ^ 2 * Δ ^ 3 = x ^ 2 * Δ * (4 * Δ ^ 2) := by ring
    _ ≤ x ^ 2 * Δ * (s + Δ) ^ 2 := by gcongr
    _ = x ^ 2 * (Δ * (s + Δ) ^ 2) := by ring

/-- **The state close to `|e, n⟩`**: its energy is that of `|e, n⟩` plus `ħ g² (n+1)/Δ`. -/
theorem abs_dressedEnergy_excited_sub_le (hΔ : 0 < detuning J) (n : ℕ) :
    |dressedEnergy J (some (n, true))
        - (J.hbar * (J.freq * n + J.atomFreq / 2)
          + J.hbar * (J.coupling ^ 2 * (n + 1) / detuning J))|
      ≤ J.hbar * (J.coupling ^ 4 * (n + 1) ^ 2 / detuning J ^ 3) := by
  have e : dressedEnergy J (some (n, true))
      - (J.hbar * (J.freq * n + J.atomFreq / 2)
        + J.hbar * (J.coupling ^ 2 * (n + 1) / detuning J))
      = J.hbar * ((rabiFrequency J n - detuning J) / 2
        - J.coupling ^ 2 * (n + 1) / detuning J) := by
    have h : J.atomFreq = detuning J + J.freq := by rw [detuning, sub_add_cancel]
    rw [dressedEnergy, h]
    ring
  rw [e, abs_mul, abs_of_pos J.hbar_pos]
  exact mul_le_mul_of_nonneg_left (abs_rabiShift_sub_le J hΔ n) J.hbar_pos.le

/-- **The state close to `|g, n+1⟩`**: its energy is that of `|g, n+1⟩` minus
`ħ g² (n+1)/Δ`. -/
theorem abs_dressedEnergy_ground_sub_le (hΔ : 0 < detuning J) (n : ℕ) :
    |dressedEnergy J (some (n, false))
        - (J.hbar * (J.freq * (n + 1) - J.atomFreq / 2)
          - J.hbar * (J.coupling ^ 2 * (n + 1) / detuning J))|
      ≤ J.hbar * (J.coupling ^ 4 * (n + 1) ^ 2 / detuning J ^ 3) := by
  have e : dressedEnergy J (some (n, false))
      - (J.hbar * (J.freq * (n + 1) - J.atomFreq / 2)
        - J.hbar * (J.coupling ^ 2 * (n + 1) / detuning J))
      = -(J.hbar * ((rabiFrequency J n - detuning J) / 2
        - J.coupling ^ 2 * (n + 1) / detuning J)) := by
    have h : J.atomFreq = detuning J + J.freq := by rw [detuning, sub_add_cancel]
    rw [dressedEnergy, h]
    ring
  rw [e, abs_neg, abs_mul, abs_of_pos J.hbar_pos]
  exact mul_le_mul_of_nonneg_left (abs_rabiShift_sub_le J hΔ n) J.hbar_pos.le

/-- **Qubit excited**: the spacing of the resonator levels is `ħ (ω + g²/Δ)`. -/
theorem abs_resonator_frequency_excited_sub_le (hΔ : 0 < detuning J) (n : ℕ) :
    |dressedEnergy J (some (n + 1, true)) - dressedEnergy J (some (n, true))
        - J.hbar * (J.freq + J.coupling ^ 2 / detuning J)|
      ≤ J.hbar * (J.coupling ^ 4 * ((n + 2) ^ 2 + (n + 1) ^ 2) / detuning J ^ 3) := by
  have h1 := abs_dressedEnergy_excited_sub_le J hΔ (n + 1)
  have h2 := abs_dressedEnergy_excited_sub_le J hΔ n
  push_cast at h1
  rw [add_assoc, one_add_one_eq_two] at h1
  have e : J.hbar * (J.coupling ^ 4 * ((n + 2) ^ 2 + (n + 1) ^ 2) / detuning J ^ 3)
      = J.hbar * (J.coupling ^ 4 * (n + 2) ^ 2 / detuning J ^ 3)
        + J.hbar * (J.coupling ^ 4 * (n + 1) ^ 2 / detuning J ^ 3) := by ring
  rw [e]
  refine le_trans (le_of_eq (congrArg abs ?_)) ((abs_sub _ _).trans (add_le_add h1 h2))
  ring

/-- **Qubit in the ground state**: the spacing of the resonator levels is `ħ (ω - g²/Δ)`. -/
theorem abs_resonator_frequency_ground_sub_le (hΔ : 0 < detuning J) (n : ℕ) :
    |dressedEnergy J (some (n + 1, false)) - dressedEnergy J (some (n, false))
        - J.hbar * (J.freq - J.coupling ^ 2 / detuning J)|
      ≤ J.hbar * (J.coupling ^ 4 * ((n + 2) ^ 2 + (n + 1) ^ 2) / detuning J ^ 3) := by
  have h1 := abs_dressedEnergy_ground_sub_le J hΔ (n + 1)
  have h2 := abs_dressedEnergy_ground_sub_le J hΔ n
  push_cast at h1
  rw [add_assoc (n : ℝ) 1 1, one_add_one_eq_two] at h1
  have e : J.hbar * (J.coupling ^ 4 * ((n + 2) ^ 2 + (n + 1) ^ 2) / detuning J ^ 3)
      = J.hbar * (J.coupling ^ 4 * (n + 2) ^ 2 / detuning J ^ 3)
        + J.hbar * (J.coupling ^ 4 * (n + 1) ^ 2 / detuning J ^ 3) := by ring
  rw [e]
  refine le_trans (le_of_eq (congrArg abs ?_)) ((abs_sub _ _).trans (add_le_add h1 h2))
  ring

end PhysicsMath.CondensedMatter.JosephsonCircuits
