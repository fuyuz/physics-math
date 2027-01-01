module

public import PhysicsMath.StatisticalMechanics.SelfOrganization.Synchronization.Adler

/-!
# A Josephson junction with a resistance and a current source

A current `I` of a source splits between the junction, which carries `I_c sin φ`, and a resistance
`R` in parallel. The voltage is `V = ħ φ'/2e` (the second relation of Josephson), so
`(ħ/2eR) φ' = I - I_c sin φ` (Stewart, McCumber). This is Adler's equation.

## Physical assumptions
- The junction carries the current `I_c sin φ`, and the voltage is `ħ φ'/2e`. For these relations
  see `Superconductivity/Josephson.lean`.
- The resistance `R` is linear; the capacitance of the junction is neglected (overdamped junction),
  and so is the thermal noise.

## Main results
- `tendsto_meanVoltage_locked`: for `|I| ≤ I_c` the voltage and its mean tend to zero
- `tendsto_meanVoltage_running`: for `|I| > I_c` the mean voltage is `sign I · R √(I² - I_c²)`

## References
- W. C. Stewart, *Current-voltage characteristics of Josephson junctions*, Appl. Phys. Lett. **12**,
  277 (1968), doi 10.1063/1.1651991
- D. E. McCumber, *Effect of ac Impedance on dc Voltage-Current Characteristics of Superconductor
  Weak-Link Junctions*, J. Appl. Phys. **39**, 3113 (1968), doi 10.1063/1.1656743
-/

@[expose] public section

open Real Filter PhysicsMath.StatisticalMechanics.SelfOrganization
open scoped Topology

namespace PhysicsMath.CondensedMatter.JosephsonCircuits

variable {ħ e R Ic I : ℝ} {φ : ℝ → ℝ}

/-- `(ħ/2eR) φ' = I - I_c sin φ` at all times. -/
def IsShuntedJunction (ħ e R Ic I : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ t, ∃ d, HasDerivAt φ d t ∧ ħ / (2 * e * R) * d = I - Ic * sin (φ t)

/-- The voltage `ħ φ'/2e` across the junction. -/
noncomputable def junctionVoltage (ħ e : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ := ħ / (2 * e) * deriv φ t

/-- The mean of the voltage over the time from `0` to `T`: `ħ (φ(T) - φ(0))/(2eT)`. -/
noncomputable def meanVoltage (ħ e : ℝ) (φ : ℝ → ℝ) (T : ℝ) : ℝ :=
  ħ / (2 * e) * ((φ T - φ 0) / T)

theorem isShuntedJunction_iff_isAdlerSolution (hħ : ħ ≠ 0) (he : e ≠ 0) (hR : R ≠ 0) :
    IsShuntedJunction ħ e R Ic I φ ↔
      IsAdlerSolution (2 * e * R / ħ * I) (2 * e * R / ħ * Ic) φ := by
  have key : ∀ t d, ħ / (2 * e * R) * d = I - Ic * sin (φ t) ↔
      d = adlerField (2 * e * R / ħ * I) (2 * e * R / ħ * Ic) (φ t) := fun t d => by
    rw [adlerField, mul_assoc (2 * e * R / ħ), ← mul_sub]
    constructor
    · intro h
      rw [← h]
      field_simp
    · intro h
      rw [h]
      field_simp
  refine forall_congr' fun t => ?_
  simp only [key]
  exact ⟨fun ⟨d, h, hd⟩ => hd ▸ h, fun h => ⟨_, h, rfl⟩⟩

/-- There is a solution from every initial phase. -/
theorem exists_isShuntedJunction (hħ : ħ ≠ 0) (he : e ≠ 0) (hR : R ≠ 0) (Ic I φ₀ : ℝ) :
    ∃ φ, φ 0 = φ₀ ∧ IsShuntedJunction ħ e R Ic I φ := by
  simp only [isShuntedJunction_iff_isAdlerSolution hħ he hR]
  exact exists_isAdlerSolution _ _ _

/-- The mean voltage is the time average of the voltage. -/
theorem meanVoltage_eq_integral (hħ : ħ ≠ 0) (he : e ≠ 0) (hR : R ≠ 0)
    (h : IsShuntedJunction ħ e R Ic I φ) (T : ℝ) :
    meanVoltage ħ e φ T = (∫ t in (0 : ℝ)..T, junctionVoltage ħ e φ t) / T := by
  have hA := (isShuntedJunction_iff_isAdlerSolution hħ he hR).1 h
  have hd : ∀ t, HasDerivAt φ (deriv φ t) t := fun t => (hA t).differentiableAt.hasDerivAt
  have hc : Continuous φ := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hcd : Continuous (deriv φ) := by
    rw [funext fun t => (hA t).deriv]
    exact (lipschitzWith_adlerField _ _).continuous.comp hc
  rw [meanVoltage]
  simp only [junctionVoltage]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hcd.intervalIntegrable _ _), mul_div_assoc]

/-- **Below the critical current there is no voltage**: for `|I| ≤ I_c` the voltage dies out, and
its mean tends to zero. -/
theorem tendsto_meanVoltage_locked (hħ : ħ ≠ 0) (he : e ≠ 0) (hR : R ≠ 0) (hI : |I| ≤ Ic)
    (h : IsShuntedJunction ħ e R Ic I φ) :
    Tendsto (junctionVoltage ħ e φ) atTop (𝓝 0) ∧
      Tendsto (meanVoltage ħ e φ) atTop (𝓝 0) := by
  have hA := (isShuntedJunction_iff_isAdlerSolution hħ he hR).1 h
  obtain ⟨L, hL, hlim⟩ := hA.tendsto_locked (by
    rw [abs_mul, abs_mul _ Ic, abs_of_nonneg ((abs_nonneg I).trans hI)]
    exact mul_le_mul_of_nonneg_left hI (abs_nonneg _))
  constructor
  · have h1 := ((lipschitzWith_adlerField (2 * e * R / ħ * I)
      (2 * e * R / ħ * Ic)).continuous.tendsto L).comp hlim
    rw [hL] at h1
    have h2 := h1.const_mul (ħ / (2 * e))
    rw [mul_zero] at h2
    refine h2.congr fun t => ?_
    rw [junctionVoltage, (hA t).deriv, Function.comp_apply]
  · have h1 := (hlim.sub_const (φ 0)).div_atTop (tendsto_id (α := ℝ) (x := atTop))
    have h2 := h1.const_mul (ħ / (2 * e))
    rw [mul_zero] at h2
    exact h2

/-- **Above the critical current** the mean voltage tends to `sign I · R √(I² - I_c²)`. -/
theorem tendsto_meanVoltage_running (hħ : ħ ≠ 0) (he : e ≠ 0) (hR : R ≠ 0) (hI : |Ic| < |I|)
    (h : IsShuntedJunction ħ e R Ic I φ) :
    Tendsto (meanVoltage ħ e φ) atTop (𝓝 (Real.sign I * (R * √(I ^ 2 - Ic ^ 2)))) := by
  have hA := (isShuntedJunction_iff_isAdlerSolution hħ he hR).1 h
  set k := 2 * e * R / ħ with hk
  have hk0 : k ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero he) hR) hħ
  have h1 := hA.tendsto_div (by
    rw [abs_mul, abs_mul]
    exact mul_lt_mul_of_pos_left hI (abs_pos.2 hk0))
  have h2 := (h1.sub ((tendsto_const_nhds (x := φ 0)).div_atTop
    (tendsto_id (α := ℝ) (x := atTop)))).const_mul (ħ / (2 * e))
  have key : Real.sign (k * I) * √((k * I) ^ 2 - (k * Ic) ^ 2)
      = k * (Real.sign I * √(I ^ 2 - Ic ^ 2)) := by
    have hsq : √((k * I) ^ 2 - (k * Ic) ^ 2) = |k| * √(I ^ 2 - Ic ^ 2) := by
      rw [mul_pow, mul_pow, ← mul_sub, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    have hsign : Real.sign (k * I) * |k| = k * Real.sign I := by
      rcases hk0.lt_or_gt with hk' | hk' <;> rcases lt_trichotomy I 0 with h | rfl | h
      · rw [Real.sign_of_neg h, Real.sign_of_pos (mul_pos_of_neg_of_neg hk' h), abs_of_neg hk']
        ring
      · rw [mul_zero, Real.sign_zero, zero_mul, mul_zero]
      · rw [Real.sign_of_pos h, Real.sign_of_neg (mul_neg_of_neg_of_pos hk' h), abs_of_neg hk']
        ring
      · rw [Real.sign_of_neg h, Real.sign_of_neg (mul_neg_of_pos_of_neg hk' h), abs_of_pos hk']
        ring
      · rw [mul_zero, Real.sign_zero, zero_mul, mul_zero]
      · rw [Real.sign_of_pos h, Real.sign_of_pos (mul_pos hk' h), abs_of_pos hk']
        ring
    rw [hsq, ← mul_assoc, hsign, mul_assoc]
  have e1 : ħ / (2 * e) * (driftFrequency (k * I) (k * Ic) - 0)
      = Real.sign I * (R * √(I ^ 2 - Ic ^ 2)) := by
    rw [sub_zero, driftFrequency, key, hk]
    field_simp
  rw [e1] at h2
  refine h2.congr fun t => ?_
  rw [meanVoltage, sub_div, id]

end PhysicsMath.CondensedMatter.JosephsonCircuits
