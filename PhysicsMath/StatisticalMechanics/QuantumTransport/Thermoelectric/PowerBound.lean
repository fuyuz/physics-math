module

public import PhysicsMath.StatisticalMechanics.QuantumTransport.Thermoelectric.Efficiency

/-!
# Whitney's bound for the power of a thermoelectric engine

Between a hot reservoir `μ_L, T_L` and a cold one `μ_R, T_R` with `μ_L ≤ μ_R`, the occupation of
the hot reservoir exceeds that of the cold one exactly above the energy
`E₁ = μ_L + T_L x`, where `x = (μ_R - μ_L)/(T_L - T_R)`. So no transmission gives a larger current
than the step that lets pass everything above `E₁`, and

`P ≤ (T_L - T_R)² x log(1 + e^{-x}) / (2π)`.

The greatest value of `x log(1 + e^{-x})` is attained at some `x₀ > 0` and is at most `1/e`
(numerically about `0.3163`). One channel of electrons therefore has a greatest power, of order
`(ΔT)²`, whatever its transmission.

## Physical assumptions
Those of `Conductor`, for one channel (`0 ≤ 𝒯 ≤ 1`).

Not covered: the greatest efficiency at a given power below the bound; interactions.

## Main results
- `thermoelectricPower_le_log`: the bound at a given voltage
- `thermoelectricPower_step`: the step transmission attains it
- `exists_greatest_thermoelectricPower`: the greatest power over all voltages and transmissions

## References
- R. S. Whitney, *Most Efficient Quantum Thermoelectric at Finite Power Output*, Phys. Rev. Lett.
  **112**, 130601 (2014)
-/

@[expose] public section

open MeasureTheory Set Filter Real PhysicsMath.Mathematics

namespace PhysicsMath.StatisticalMechanics.QuantumTransport

variable {𝒯 : ℝ → ℝ} {μL μR TL TR : ℝ}

/-- The hot reservoir has the larger occupation exactly above `μ_L + T_L x`. -/
private theorem occupation_sub_pos_iff (hR : 0 < TR) (hlt : TR < TL) (E : ℝ) :
    0 < reservoirOccupation μL TL E - reservoirOccupation μR TR E
      ↔ μL + TL * ((μR - μL) / (TL - TR)) < E := by
  have hL := hR.trans hlt
  have d := sub_pos.2 hlt
  rw [sub_pos, reservoirOccupation, reservoirOccupation, strictAnti_fermi.lt_iff_gt,
    div_lt_div_iff₀ hL hR, mul_div_assoc', ← lt_sub_iff_add_lt', div_lt_iff₀ d]
  constructor <;> intro h <;> linear_combination h

/-- `∫_{E₁}^∞ (f_L - f_R) = (T_L - T_R) log(1 + e^{-x})`. -/
private theorem integral_Ioi_occupation_sub (μL μR : ℝ) (hR : 0 < TR) (hlt : TR < TL) :
    ∫ E in Ioi (μL + TL * ((μR - μL) / (TL - TR))),
        (reservoirOccupation μL TL E - reservoirOccupation μR TR E)
      = (TL - TR) * log (1 + exp (-((μR - μL) / (TL - TR)))) := by
  have hL := hR.trans hlt
  have d := sub_pos.2 hlt
  set x := (μR - μL) / (TL - TR) with hx
  set E₁ := μL + TL * x with hE₁
  have tail : ∀ {μ T : ℝ}, 0 < T → (E₁ - μ) / T = x →
      IntegrableOn (fun E => fermi ((E - μ) / T)) (Ioi E₁)
      ∧ ∫ E in Ioi E₁, fermi ((E - μ) / T) = T * log (1 + exp (-x)) := by
    intro μ T hT h
    have e : (fun E => fermi ((E - μ) / T)) = fun E => fermi (T⁻¹ * (E - μ)) := by
      funext E
      rw [inv_mul_eq_div]
    have h' : T⁻¹ * (E₁ - μ) = x := by rw [inv_mul_eq_div, h]
    have i : IntegrableOn (fun E => fermi (T⁻¹ * E)) (Ioi (E₁ - μ)) := by
      rw [integrableOn_Ioi_comp_mul_left_iff fermi _ (inv_pos.2 hT)]
      exact integrableOn_fermi_Ioi _
    have shift : MeasurePreserving (fun E : ℝ => E - μ) volume volume :=
      measurePreserving_sub_right volume μ
    have emb : MeasurableEmbedding (fun E : ℝ => E - μ) :=
      (MeasurableEquiv.subRight μ).measurableEmbedding
    have pre : (fun E : ℝ => E - μ) ⁻¹' Ioi (E₁ - μ) = Ioi E₁ := by
      ext E
      simp
    rw [e]
    constructor
    · have := (shift.integrableOn_comp_preimage emb).2 i
      rwa [pre] at this
    · have := shift.setIntegral_preimage_emb emb (fun E => fermi (T⁻¹ * E)) (Ioi (E₁ - μ))
      rw [pre] at this
      rw [this, integral_comp_mul_left_Ioi fermi _ (inv_pos.2 hT), h', integral_fermi_Ioi,
        inv_inv, smul_eq_mul]
  have eL : (E₁ - μL) / TL = x := by
    rw [hE₁, add_sub_cancel_left, mul_div_cancel_left₀ _ hL.ne']
  have eR : (E₁ - μR) / TR = x := by
    have h : x * (TL - TR) = μR - μL := div_mul_cancel₀ _ d.ne'
    rw [div_eq_iff hR.ne', hE₁]
    linear_combination h
  simp only [reservoirOccupation]
  rw [integral_sub (tail hL eL).1 (tail hR eR).1, (tail hL eL).2, (tail hR eR).2]
  ring

/-- The **step** transmission lets pass every energy above `μ_L + T_L x` and nothing below. -/
noncomputable def stepTransmission (μL μR TL TR : ℝ) : ℝ → ℝ :=
  (Ioi (μL + TL * ((μR - μL) / (TL - TR)))).indicator fun _ => 1

theorem measurable_stepTransmission (μL μR TL TR : ℝ) :
    Measurable (stepTransmission μL μR TL TR) :=
  measurable_const.indicator measurableSet_Ioi

theorem stepTransmission_nonneg (μL μR TL TR E : ℝ) : 0 ≤ stepTransmission μL μR TL TR E :=
  indicator_nonneg (fun _ _ => zero_le_one) _

theorem stepTransmission_le_one (μL μR TL TR E : ℝ) : stepTransmission μL μR TL TR E ≤ 1 :=
  indicator_le_self' (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) E

private theorem integral_stepTransmission (μL μR : ℝ) (hR : 0 < TR) (hlt : TR < TL) :
    ∫ E, stepTransmission μL μR TL TR E
        * (reservoirOccupation μL TL E - reservoirOccupation μR TR E)
      = (TL - TR) * log (1 + exp (-((μR - μL) / (TL - TR)))) := by
  rw [← integral_Ioi_occupation_sub μL μR hR hlt,
    ← MeasureTheory.integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (ae_of_all _ fun E => ?_)
  by_cases h : E ∈ Ioi (μL + TL * ((μR - μL) / (TL - TR)))
  · simp only [stepTransmission, indicator_of_mem h, one_mul]
  · simp only [stepTransmission, indicator_of_notMem h, zero_mul]

/-- **The step transmission** gives the power `(T_L - T_R)² x log(1 + e^{-x}) / (2π)`. -/
theorem thermoelectricPower_step (μL μR : ℝ) (hR : 0 < TR) (hlt : TR < TL) :
    thermoelectricPower (stepTransmission μL μR TL TR) μL TL μR TR
      = (TL - TR) ^ 2 * ((μR - μL) / (TL - TR)
          * log (1 + exp (-((μR - μL) / (TL - TR))))) / (2 * π) := by
  have d := (sub_pos.2 hlt).ne'
  rw [thermoelectricPower, landauerCurrent, integral_stepTransmission μL μR hR hlt]
  field_simp

/-- **Whitney's bound** at a given voltage: no transmission between `0` and `1` gives more power
than the step, `P ≤ (T_L - T_R)² x log(1 + e^{-x}) / (2π)` with `x = (μ_R - μ_L)/(T_L - T_R)`. -/
theorem thermoelectricPower_le_log (hm : Measurable 𝒯) (h0 : ∀ E, 0 ≤ 𝒯 E)
    (h1 : ∀ E, 𝒯 E ≤ 1) (hμ : μL ≤ μR) (hR : 0 < TR) (hlt : TR < TL) :
    thermoelectricPower 𝒯 μL TL μR TR
      ≤ (TL - TR) ^ 2 * ((μR - μL) / (TL - TR)
          * log (1 + exp (-((μR - μL) / (TL - TR))))) / (2 * π) := by
  have hL := hR.trans hlt
  rw [← thermoelectricPower_step μL μR hR hlt]
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hμ)
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 two_pi_pos.le)
  have i : ∀ {𝒮 : ℝ → ℝ}, Measurable 𝒮 → (∀ E, 0 ≤ 𝒮 E) → (∀ E, 𝒮 E ≤ 1) →
      Integrable fun E => 𝒮 E
        * (reservoirOccupation μL TL E - reservoirOccupation μR TR E) := by
    intro 𝒮 m n o
    simpa only [zero_mul, add_zero, one_mul] using
      integrable_mul_reservoirOccupation_sub m n o 1 0 μL μR hL hR
  refine integral_mono (i hm h0 h1) (i (measurable_stepTransmission ..)
    (stepTransmission_nonneg μL μR TL TR) (stepTransmission_le_one μL μR TL TR)) fun E => ?_
  have pos := occupation_sub_pos_iff (μL := μL) (μR := μR) hR hlt E
  by_cases h : μL + TL * ((μR - μL) / (TL - TR)) < E
  · simp only [stepTransmission, indicator_of_mem (mem_Ioi.2 h), one_mul]
    exact mul_le_of_le_one_left (pos.2 h).le (h1 E)
  · simp only [stepTransmission, indicator_of_notMem (show E ∉ Ioi _ from h), zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (h0 E) (not_lt.1 fun p => h (pos.1 p))

/-- **The greatest power of one channel.** There is a ratio `x₀ > 0` of voltage to temperature
difference such that for all temperatures no transmission and no voltage against the current give
more than `(T_L - T_R)² c / (2π)` with `c = x₀ log(1 + e^{-x₀}) ≤ 1/e`, and the step
transmission at the voltage `x₀ (T_L - T_R)` gives exactly this. -/
theorem exists_greatest_thermoelectricPower :
    ∃ x₀ : ℝ, 0 < x₀ ∧ x₀ * log (1 + exp (-x₀)) ≤ exp (-1) ∧
      ∀ TL TR μL : ℝ, 0 < TR → TR < TL →
        (∀ (𝒯 : ℝ → ℝ) (μR : ℝ), Measurable 𝒯 → (∀ E, 0 ≤ 𝒯 E) → (∀ E, 𝒯 E ≤ 1) → μL ≤ μR →
          thermoelectricPower 𝒯 μL TL μR TR
            ≤ (TL - TR) ^ 2 * (x₀ * log (1 + exp (-x₀))) / (2 * π)) ∧
        thermoelectricPower (stepTransmission μL (μL + x₀ * (TL - TR)) TL TR) μL TL
            (μL + x₀ * (TL - TR)) TR
          = (TL - TR) ^ 2 * (x₀ * log (1 + exp (-x₀))) / (2 * π) := by
  obtain ⟨x₀, pos, max, le⟩ := exists_max_mul_log_one_add_exp_neg
  refine ⟨x₀, pos, le, fun TL TR μL hR hlt => ⟨fun 𝒯 μR hm h0 h1 hμ => ?_, ?_⟩⟩
  · refine (thermoelectricPower_le_log hm h0 h1 hμ hR hlt).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (max _) (sq_nonneg _))
      two_pi_pos.le
  · have e : (μL + x₀ * (TL - TR) - μL) / (TL - TR) = x₀ := by
      rw [add_sub_cancel_left, mul_div_cancel_right₀ _ (sub_pos.2 hlt).ne']
    rw [thermoelectricPower_step μL _ hR hlt, e]

end PhysicsMath.StatisticalMechanics.QuantumTransport
