module

public import PhysicsMath.Mathematics.FermiTail
public import PhysicsMath.StatisticalMechanics.QuantumTransport.Conductor

/-!
# Carnot's bound for a thermoelectric engine

A conductor between a hot reservoir `μ_L, T_L` and a cold one `μ_R, T_R` drives charge against
the voltage, `μ_L < μ_R`. It delivers the **power** `P = (μ_R - μ_L) I` and takes the heat `J_L`
per time from the hot reservoir. The second law of `Conductor` gives Carnot's bound for the
efficiency, `P/J_L ≤ 1 - T_R/T_L`, for every transmission. The bound is strict if the conductor
transmits on a set of energies of positive measure.

## Physical assumptions
Those of `Conductor`: the reservoirs and the transmission are inputs. The transmission may be
chosen for the temperatures and chemical potentials, but does not depend on the current.

Not covered: interactions, inelastic scattering, heat carried by phonons.

## Main definitions
- `thermoelectricPower`

## Main results
- `heatCurrent_right_eq`: `J_R = J_L - P`
- `thermoelectricPower_le_carnot`, `efficiency_le_carnot`, `efficiency_lt_carnot`
- `entropyProduction_pos`

## References
- U. Sivan, Y. Imry, *Multichannel Landauer formula for thermoelectric transport with application
  to thermopower near the mobility edge*, Phys. Rev. B **33**, 551 (1986)
- G. D. Mahan, J. O. Sofo, *The best thermoelectric*, Proc. Natl. Acad. Sci. USA **93**, 7436
  (1996)
-/

@[expose] public section

open MeasureTheory Filter Real PhysicsMath.Mathematics

namespace PhysicsMath.StatisticalMechanics.QuantumTransport

/-- The **power** `(μ_R - μ_L) I` of the current that flows from the left to the right reservoir
against a difference of chemical potential. -/
noncomputable def thermoelectricPower (𝒯 : ℝ → ℝ) (μL TL μR TR : ℝ) : ℝ :=
  (μR - μL) * landauerCurrent 𝒯 μL TL μR TR

variable {𝒯 : ℝ → ℝ} {μL μR TL TR : ℝ} (hm : Measurable 𝒯) (h0 : ∀ E, 0 ≤ 𝒯 E)
  (h1 : ∀ E, 𝒯 E ≤ 1)
include hm h0 h1

/-- **Conservation of energy**: the heat that enters the right reservoir is the heat that leaves
the left one minus the power. -/
theorem heatCurrent_right_eq (hL : 0 < TL) (hR : 0 < TR) :
    heatCurrent 𝒯 μR μL TL μR TR
      = heatCurrent 𝒯 μL μL TL μR TR - thermoelectricPower 𝒯 μL TL μR TR := by
  have i1 := integrable_mul_reservoirOccupation_sub hm h0 h1 (-μL) 1 μL μR hL hR
  have i2 := integrable_mul_reservoirOccupation_sub hm h0 h1 1 0 μL μR hL hR
  simp only [one_mul, neg_add_eq_sub] at i1
  simp only [zero_mul, add_zero, one_mul] at i2
  rw [thermoelectricPower, heatCurrent, heatCurrent, landauerCurrent, mul_left_comm (μR - μL),
    ← mul_sub, ← integral_const_mul (μR - μL), ← integral_sub i1 (i2.const_mul _)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun E => ?_)
  ring

/-- **Carnot's bound** for the power: `P ≤ (1 - T_R/T_L) J_L`. -/
theorem thermoelectricPower_le_carnot (hL : 0 < TL) (hR : 0 < TR) :
    thermoelectricPower 𝒯 μL TL μR TR ≤ (1 - TR / TL) * heatCurrent 𝒯 μL μL TL μR TR := by
  have h := entropyProduction_nonneg hm h0 h1 μL μR hL hR
  rw [entropyProduction, heatCurrent_right_eq hm h0 h1 hL hR, sub_nonneg,
    div_le_div_iff₀ hL hR] at h
  rw [one_sub_div hL.ne', div_mul_eq_mul_div, le_div_iff₀ hL]
  linear_combination h

/-- **Carnot's bound**: the efficiency `P/J_L` of an engine that takes heat from the left
reservoir is at most `1 - T_R/T_L`. -/
theorem efficiency_le_carnot (hL : 0 < TL) (hR : 0 < TR)
    (hJ : 0 < heatCurrent 𝒯 μL μL TL μR TR) :
    thermoelectricPower 𝒯 μL TL μR TR / heatCurrent 𝒯 μL μL TL μR TR ≤ 1 - TR / TL :=
  (div_le_iff₀ hJ).2 (thermoelectricPower_le_carnot hm h0 h1 hL hR)

/-- The entropy production is positive for reservoirs of different temperatures if the conductor
transmits on a set of energies of positive measure. -/
theorem entropyProduction_pos (hL : 0 < TL) (hR : 0 < TR) (hne : TL ≠ TR)
    (ht : 0 < volume {E | 0 < 𝒯 E}) : 0 < entropyProduction 𝒯 μL TL μR TR := by
  rw [entropyProduction_eq_integral hm h0 h1 μL μR hL hR]
  refine mul_pos (inv_pos.2 two_pi_pos) ?_
  have nn : ∀ E, 0 ≤ 𝒯 E * ((reservoirOccupation μL TL E - reservoirOccupation μR TR E)
      * ((E - μR) / TR - (E - μL) / TL)) := fun E =>
    mul_nonneg (h0 E) (fermi_sub_mul_sub_nonneg _ _)
  have int : Integrable fun E => 𝒯 E
      * ((reservoirOccupation μL TL E - reservoirOccupation μR TR E)
        * ((E - μR) / TR - (E - μL) / TL)) := by
    have h := integrable_mul_reservoirOccupation_sub hm h0 h1 (μL / TL - μR / TR)
      (TR⁻¹ - TL⁻¹) μL μR hL hR
    refine h.congr (ae_of_all _ fun E => ?_)
    ring
  rw [integral_pos_iff_support_of_nonneg nn int]
  -- the two Fermi functions agree at one energy only
  set E₀ := (μR * TL - μL * TR) / (TL - TR) with hE₀
  have h : {E | 0 < 𝒯 E} \ {E₀} ⊆ Function.support fun E => 𝒯 E
      * ((reservoirOccupation μL TL E - reservoirOccupation μR TR E)
        * ((E - μR) / TR - (E - μL) / TL)) := by
    rintro E ⟨hE, hne'⟩
    have hxy : (E - μL) / TL ≠ (E - μR) / TR := by
      intro h
      rw [div_eq_div_iff hL.ne' hR.ne'] at h
      refine hne' ?_
      rw [Set.mem_singleton_iff, hE₀, eq_div_iff (sub_ne_zero.2 hne)]
      linear_combination -h
    exact mul_ne_zero (ne_of_gt hE) (fermi_sub_mul_sub_pos hxy).ne'
  refine lt_of_lt_of_le ?_ (measure_mono h)
  rwa [measure_sdiff_null volume_singleton]

/-- **The bound of Carnot is not reached** by a conductor that transmits on a set of positive
measure. -/
theorem efficiency_lt_carnot (hR : 0 < TR) (hlt : TR < TL) (ht : 0 < volume {E | 0 < 𝒯 E})
    (hJ : 0 < heatCurrent 𝒯 μL μL TL μR TR) :
    thermoelectricPower 𝒯 μL TL μR TR / heatCurrent 𝒯 μL μL TL μR TR < 1 - TR / TL := by
  have hL := hR.trans hlt
  have h := entropyProduction_pos (μL := μL) (μR := μR) hm h0 h1 hL hR hlt.ne' ht
  rw [entropyProduction, heatCurrent_right_eq hm h0 h1 hL hR, sub_pos,
    div_lt_div_iff₀ hL hR] at h
  rw [div_lt_iff₀ hJ, one_sub_div hL.ne', div_mul_eq_mul_div, lt_div_iff₀ hL]
  linear_combination h

end PhysicsMath.StatisticalMechanics.QuantumTransport
