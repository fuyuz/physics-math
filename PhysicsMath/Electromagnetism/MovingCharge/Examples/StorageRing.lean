module

public import Mathlib.Analysis.Real.Pi.Bounds
public import PhysicsMath.Electromagnetism.MovingCharge.Accelerators

/-!
# Example: synchrotron radiation in a storage ring

An electron of energy `E` on a circle of radius `ρ` loses per turn
`0.0885 MeV (E/GeV)⁴ (ρ/m)⁻¹ v³`,
where `v` is its speed, close to `1` at high energy. For a proton of the same energy the factor `γ⁴`
is smaller by `(mₑ/mₚ)⁴ ≈ 9·10⁻¹⁴`; the factor `v³` differs as well, but is close to `1` for both if
the energy is large compared with the mass of the proton.

The numbers are data, not results of the theory: `α = 1/137.035999`,
`ħc = 197.3269804 eV nm`, `mₑ c² = 510998.95 eV` and `mₚ/mₑ = 1836.15267`.

## Physical assumptions
- Those of `Accelerators.lean`. In Heaviside–Lorentz units the charge of the electron is given by
  `q² = 4π α ħc`. Energies are in electronvolts and lengths in metres.

## Main results
- `electron_loss_per_turn`
- `ringCoefficient_bounds`: the coefficient lies between `0.0884` and `0.0885 MeV m`
- `proton_suppression`

## References
- J. Schwinger, *On the Classical Radiation of Accelerated Electrons*, Phys. Rev. **75** (1949)
  1912
- J. D. Jackson, *Classical Electrodynamics*, 3rd ed., ch. 14
-/

@[expose] public section

open PhysicsMath.Mathematics
open scoped Real

namespace PhysicsMath.Electromagnetism.MovingCharge

/-- The fine-structure constant. -/
noncomputable def fineStructureValue : ℝ := 1 / 137.035999

/-- `ħc` in electronvolt metres. -/
noncomputable def hbarLightValue : ℝ := 197.3269804 / 10 ^ 9

/-- The rest energy of the electron in electronvolts. -/
noncomputable def electronEnergyValue : ℝ := 510998.95

/-- The ratio of the masses of proton and electron. -/
noncomputable def protonElectronRatio : ℝ := 1836.15267

/-- The loss per turn at `1 GeV` on a radius of `1 m` with `v = 1`, in electronvolts:
`(4π/3) α ħc (GeV/mₑ)⁴`. -/
noncomputable def ringCoefficient : ℝ :=
  4 * π / 3 * fineStructureValue * hbarLightValue * (10 ^ 9 / electronEnergyValue) ^ 4

theorem ringCoefficient_bounds : 88400 < ringCoefficient ∧ ringCoefficient < 88500 := by
  have e : ringCoefficient = π * (4 / 3 * fineStructureValue * hbarLightValue
      * (10 ^ 9 / electronEnergyValue) ^ 4) := by
    rw [ringCoefficient]
    ring
  have h1 : (28155 : ℝ) < 4 / 3 * fineStructureValue * hbarLightValue
      * (10 ^ 9 / electronEnergyValue) ^ 4 := by
    norm_num [fineStructureValue, hbarLightValue, electronEnergyValue]
  have h2 : 4 / 3 * fineStructureValue * hbarLightValue
      * (10 ^ 9 / electronEnergyValue) ^ 4 < (28165 : ℝ) := by
    norm_num [fineStructureValue, hbarLightValue, electronEnergyValue]
  rw [e]
  constructor
  · calc (88400 : ℝ) < 3.1415 * 28155 := by norm_num
      _ < _ := mul_lt_mul'' Real.pi_gt_d4 h1 (by norm_num) (by norm_num)
  · calc _ < (3.1416 : ℝ) * 28165 :=
        mul_lt_mul'' Real.pi_lt_d4 h2 Real.pi_pos.le (by linarith)
      _ < 88500 := by norm_num

/-- **The loss per turn of an electron** of energy `E`, in electronvolts. -/
theorem electron_loss_per_turn {q E ρ : ℝ} (hq : q ^ 2 = 4 * π * fineStructureValue
    * hbarLightValue) (hρ : 0 < ρ) (hE : electronEnergyValue < E) :
    let v := √(1 - (electronEnergyValue / E) ^ 2)
    ∫ t in (0 : ℝ)..2 * π * ρ / v,
        lienardPower q (deriv (circularPath ρ v) t) (deriv (deriv (circularPath ρ v)) t)
      = ringCoefficient * (E / 10 ^ 9) ^ 4 * v ^ 3 / ρ := by
  intro v
  have hm : 0 < electronEnergyValue := by norm_num [electronEnergyValue]
  have hE0 : 0 < E := hm.trans hE
  have h1 : electronEnergyValue / E < 1 := (div_lt_one hE0).2 hE
  have h2 : 0 < electronEnergyValue / E := div_pos hm hE0
  have h3 : 0 < 1 - (electronEnergyValue / E) ^ 2 :=
    sub_pos.2 (pow_lt_one₀ h2.le h1 two_ne_zero)
  have hv0 : 0 < v := Real.sqrt_pos.2 h3
  have hv2 : v ^ 2 = 1 - (electronEnergyValue / E) ^ 2 := Real.sq_sqrt h3.le
  have hv : v < 1 := (pow_lt_one_iff_of_nonneg hv0.le two_ne_zero).1
    (by rw [hv2]; linarith [pow_pos h2 2])
  have hγ : (1 - v ^ 2)⁻¹ = (E / electronEnergyValue) ^ 2 := by
    rw [hv2, sub_sub_cancel, ← inv_pow, inv_div]
  rw [integral_lienardPower_circularPath hρ hv0 hv, hγ, hq, ringCoefficient]
  have := hm.ne'
  have := hρ.ne'
  generalize electronEnergyValue = m at *
  field_simp

/-- A particle of the same energy and `M` times the mass of the electron has a factor `γ⁴` smaller
by `M⁴`; for the proton this is between `8.7·10⁻¹⁴` and `8.9·10⁻¹⁴`. -/
theorem proton_suppression (E : ℝ) :
    (E / (protonElectronRatio * electronEnergyValue)) ^ 4
        = (protonElectronRatio⁻¹) ^ 4 * (E / electronEnergyValue) ^ 4
      ∧ 8.7 / 10 ^ 14 < (protonElectronRatio⁻¹) ^ 4
      ∧ (protonElectronRatio⁻¹) ^ 4 < 8.9 / 10 ^ 14 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← mul_pow, inv_mul_eq_div, div_div, mul_comm]
  · norm_num [protonElectronRatio]
  · norm_num [protonElectronRatio]

end PhysicsMath.Electromagnetism.MovingCharge
