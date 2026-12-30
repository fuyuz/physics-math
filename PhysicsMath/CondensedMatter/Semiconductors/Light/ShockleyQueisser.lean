module

public import PhysicsMath.CondensedMatter.Semiconductors.Light.SolarCell
public import PhysicsMath.Mathematics.BoseIntegrals
public import PhysicsMath.Mathematics.PlanckTail

/-!
# The limit of Shockley and Queisser

No solar cell with one gap converts sunlight with more than a certain efficiency. The work is at
most `eV J/e ≤ E_g f Φ(T_s, 0)`, and all the light of the sun carries
`f ∫₀^∞ E³/(e^{E/T_s} - 1) dE = f π⁴ T_s⁴/15` (in the same units). Hence the efficiency is at
most `u(E_g/T_s)`, `u(x) = (15/π⁴) x ∫ₓ^∞ t²/(eᵗ - 1) dt`, and `u < 0.445` **for every gap and
every temperature of the sun**, while `u(2.17) > 0.438`. This is the ultimate efficiency of
Shockley and Queisser; emission of the cell lowers it further (`SolarCell.lean`).

## Physical assumptions
- Those of `SolarCell.lean`.

## Main results
- `work_le`: `eV J/e ≤ E_g f Φ(T_s, 0)`
- `solarPower_eq`: `f π⁴ T_s⁴/15`
- `efficiency_le`: **the efficiency is at most `u(E_g/T_s)`, and below `0.445`**

## Not covered
Cells with several gaps, non-radiative recombination, the absorption of the atmosphere (the sun is a
black body here), and the lower limit that the emission of the cell gives for known `f` and `T_c`.

## References
- W. Shockley, H. J. Queisser, *Detailed Balance Limit of Efficiency of p-n Junction Solar Cells*,
  J. Appl. Phys. **32**, 510 (1961)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Semiconductors

open Real MeasureTheory Set PhysicsMath.Mathematics

/-- The energy that the sun sends, `f ∫₀^∞ E³/(e^{E/T_s} - 1) dE`, up to the factor
`1/(4π² ħ³ c²)`. -/
noncomputable def solarPower (Ts f : ℝ) : ℝ := f * ∫ E in Ioi 0, E ^ 3 * bose (E / Ts)

variable {Eg Ts Tc f μ : ℝ}

/-- `f π⁴ T_s⁴/15`. -/
theorem solarPower_eq (hTs : 0 < Ts) (f : ℝ) : solarPower Ts f = f * (π ^ 4 * Ts ^ 4 / 15) := by
  have h := integral_comp_mul_left_Ioi (fun x => x ^ 3 / (exp x - 1)) 0 (inv_pos.2 hTs)
  rw [mul_zero, integral_cube_div_exp_sub_one, inv_inv, smul_eq_mul] at h
  have e : ∀ E : ℝ, E ^ 3 * bose (E / Ts) = Ts ^ 3 * ((Ts⁻¹ * E) ^ 3 / (exp (Ts⁻¹ * E) - 1)) := by
    intro E
    rw [bose, inv_mul_eq_div, div_pow, ← div_eq_mul_inv]
    have := hTs.ne'
    field_simp
  rw [solarPower, setIntegral_congr_fun measurableSet_Ioi fun E _ => e E, integral_const_mul, h]
  ring

/-- The photons of the sun above the gap, `Φ(T_s, 0) = T_s³ ∫ₓ^∞ t²/(eᵗ - 1) dt`,
`x = E_g/T_s`. -/
theorem photonIntegral_zero_eq (hTs : 0 < Ts) (Eg : ℝ) :
    photonIntegral Eg Ts 0 = Ts ^ 3 * ∫ t in Ioi (Eg / Ts), t ^ 2 / (exp t - 1) := by
  have h := integral_comp_mul_left_Ioi (fun x => x ^ 2 / (exp x - 1)) Eg (inv_pos.2 hTs)
  rw [inv_inv, smul_eq_mul, inv_mul_eq_div] at h
  have e : ∀ E : ℝ, E ^ 2 * bose ((E - 0) / Ts)
      = Ts ^ 2 * ((Ts⁻¹ * E) ^ 2 / (exp (Ts⁻¹ * E) - 1)) := by
    intro E
    rw [sub_zero, bose, inv_mul_eq_div, div_pow, ← div_eq_mul_inv]
    have := hTs.ne'
    field_simp
  rw [photonIntegral, setIntegral_congr_fun measurableSet_Ioi fun E _ => e E,
    integral_const_mul, h]
  ring

/-- **The work of a cell is at most `E_g` times the number of photons of the sun above the
gap.** -/
theorem work_le (hEg : 0 < Eg) (hTc : 0 < Tc) (hTs : 0 < Ts) (hf : 0 ≤ f)
    (h0 : 0 ≤ μ) (hμ : μ < Eg) :
    μ * cellCurrent Eg Ts Tc f μ ≤ Eg * (f * photonIntegral Eg Ts 0) := by
  have pos : ∀ T, 0 < T → 0 ≤ photonIntegral Eg T 0 := fun T hT =>
    setIntegral_nonneg measurableSet_Ioi fun E (hE : Eg < E) =>
      mul_nonneg (sq_nonneg E) (bose_pos (div_pos (by linarith) hT)).le
  have mono : photonIntegral Eg Tc 0 ≤ photonIntegral Eg Tc μ :=
    (strictMonoOn_photonIntegral hEg hTc).monotoneOn hEg hμ h0
  have le : cellCurrent Eg Ts Tc f μ ≤ f * photonIntegral Eg Ts 0 := by
    have := mul_nonneg hf (pos Tc hTc)
    unfold cellCurrent
    linear_combination mono + this
  exact (mul_le_mul_of_nonneg_left le h0).trans
    (mul_le_mul_of_nonneg_right hμ.le (mul_nonneg hf (pos Ts hTs)))

/-- **The limit of Shockley and Queisser**: the efficiency, the work divided by the energy of all
the light of the sun, is at most `u(E_g/T_s)`, and below `0.445` for every gap. -/
theorem efficiency_le (hEg : 0 < Eg) (hTc : 0 < Tc) (hTs : 0 < Ts) (hf : 0 < f)
    (h0 : 0 ≤ μ) (hμ : μ < Eg) :
    μ * cellCurrent Eg Ts Tc f μ / solarPower Ts f ≤ thresholdYield (Eg / Ts)
      ∧ μ * cellCurrent Eg Ts Tc f μ / solarPower Ts f < 0.445 := by
  have P : 0 < solarPower Ts f := by
    rw [solarPower_eq hTs]
    exact mul_pos hf (div_pos (mul_pos (pow_pos pi_pos 4) (pow_pos hTs 4)) (by norm_num))
  have le : μ * cellCurrent Eg Ts Tc f μ / solarPower Ts f ≤ thresholdYield (Eg / Ts) := by
    rw [div_le_iff₀ P]
    refine (work_le hEg hTc hTs hf.le h0 hμ).trans_eq ?_
    rw [photonIntegral_zero_eq hTs, solarPower_eq hTs, thresholdYield]
    have := pi_pos.ne'
    have := hTs.ne'
    field_simp
  exact ⟨le, le.trans_lt (thresholdYield_lt (div_pos hEg hTs))⟩

end PhysicsMath.CondensedMatter.Semiconductors
