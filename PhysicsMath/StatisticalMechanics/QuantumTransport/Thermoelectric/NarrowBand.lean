module

public import PhysicsMath.StatisticalMechanics.QuantumTransport.Thermoelectric.Efficiency
public import PhysicsMath.StatisticalMechanics.QuantumTransport.Thermoelectric.Seebeck

/-!
# A narrow band reaches Carnot's efficiency

A conductor that transmits only the energies in `[E₀, E₀ + δ]` carries, for `δ → 0`, the heat
`E₀ - μ_L` with every electron. Its efficiency tends to `(μ_R - μ_L)/(E₀ - μ_L)`, which is
Carnot's `1 - T_R/T_L` exactly at the energy where the two reservoirs have the same occupation,
`(E₀ - μ_L)/T_L = (E₀ - μ_R)/T_R` (Mahan and Sofo; Humphrey, Newbury, Taylor and Linke). There the
power vanishes even relative to `δ`. In linear response the heat conductance without a current of
such a band vanishes relative to its conductance, `K/(T L 0) → 0`: the law of Wiedemann and Franz,
`K/(T L 0) = π²/3`, fails.

## Physical assumptions
Those of `Conductor`; the transmission of the band is an input that describes the system.

## Main definitions
- `bandTransmission E₀ δ`

## Main results
- `tendsto_efficiency_band`: the efficiency of a narrow band
- `eq_carnot_iff_band`: it is Carnot's exactly at equal occupations
- `tendsto_thermoelectricPower_band_div`: the power per width
- `tendsto_openHeatConductance_band_div`: `K/(T L 0) → 0`

## References
- G. D. Mahan, J. O. Sofo, *The best thermoelectric*, Proc. Natl. Acad. Sci. USA **93**, 7436
  (1996)
- T. E. Humphrey, R. Newbury, R. P. Taylor, H. Linke, *Reversible Quantum Brownian Heat Engines
  for Electrons*, Phys. Rev. Lett. **89**, 116801 (2002)
-/

@[expose] public section

open MeasureTheory Set Filter Real PhysicsMath.Mathematics intervalIntegral
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.QuantumTransport

/-- The transmission of an ideal **band**: `1` on `[E₀, E₀ + δ]` and `0` elsewhere. -/
noncomputable def bandTransmission (E₀ δ : ℝ) : ℝ → ℝ := (Icc E₀ (E₀ + δ)).indicator fun _ => 1

theorem measurable_bandTransmission (E₀ δ : ℝ) : Measurable (bandTransmission E₀ δ) :=
  measurable_const.indicator measurableSet_Icc

theorem bandTransmission_nonneg (E₀ δ E : ℝ) : 0 ≤ bandTransmission E₀ δ E :=
  indicator_nonneg (fun _ _ => zero_le_one) _

theorem bandTransmission_le_one (E₀ δ E : ℝ) : bandTransmission E₀ δ E ≤ 1 :=
  indicator_le_self' (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) E

private theorem integral_bandTransmission_mul {E₀ δ : ℝ} (hδ : 0 ≤ δ) (g : ℝ → ℝ) :
    ∫ E, bandTransmission E₀ δ E * g E = ∫ E in E₀..E₀ + δ, g E := by
  rw [integral_of_le (le_add_of_nonneg_right hδ), ← integral_Icc_eq_integral_Ioc,
    ← MeasureTheory.integral_indicator measurableSet_Icc]
  refine integral_congr_ae (ae_of_all _ fun E => ?_)
  by_cases h : E ∈ Icc E₀ (E₀ + δ)
  · simp [bandTransmission, h]
  · simp [bandTransmission, h]

private theorem tendsto_average {g : ℝ → ℝ} (hg : Continuous g) (a : ℝ) :
    Tendsto (fun δ => (∫ E in a..a + δ, g E) / δ) (𝓝[>] 0) (𝓝 (g a)) := by
  have d : HasDerivAt (fun x => ∫ E in a..x, g E) (g a) a :=
    integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  refine d.tendsto_slope_zero_right.congr fun δ => ?_
  rw [integral_same, sub_zero, smul_eq_mul, inv_mul_eq_div]

variable {μL μR TL TR E₀ : ℝ}

private theorem continuous_occupation_sub :
    Continuous fun E => reservoirOccupation μL TL E - reservoirOccupation μR TR E :=
  (continuous_fermi.comp (by fun_prop)).sub (continuous_fermi.comp (by fun_prop))

private theorem thermoelectricPower_band {δ : ℝ} (hδ : 0 ≤ δ) :
    thermoelectricPower (bandTransmission E₀ δ) μL TL μR TR = (μR - μL) * ((2 * π)⁻¹
      * ∫ E in E₀..E₀ + δ, (reservoirOccupation μL TL E - reservoirOccupation μR TR E)) := by
  rw [thermoelectricPower, landauerCurrent, integral_bandTransmission_mul hδ]

private theorem heatCurrent_band {δ : ℝ} (hδ : 0 ≤ δ) :
    heatCurrent (bandTransmission E₀ δ) μL μL TL μR TR = (2 * π)⁻¹
      * ∫ E in E₀..E₀ + δ,
        (E - μL) * (reservoirOccupation μL TL E - reservoirOccupation μR TR E) := by
  rw [heatCurrent, ← integral_bandTransmission_mul hδ]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun E => ?_)
  ring

/-- Just above `E₀` the difference of the occupations has one sign. -/
private theorem eventually_sign (hne : TL ≠ TR) (E₀ : ℝ) :
    ∃ s : ℝ, ∀ᶠ δ in 𝓝[>] 0, ∀ E ∈ Ioc E₀ (E₀ + δ),
      0 < s * (reservoirOccupation μL TL E - reservoirOccupation μR TR E) := by
  set d := fun E => (E - μR) / TR - (E - μL) / TL with hd
  set c := TR⁻¹ - TL⁻¹ with hc
  have c0 : c ≠ 0 := sub_ne_zero.2 fun h => hne (inv_injective h).symm
  have lin : ∀ E, d E = d E₀ + c * (E - E₀) := fun E => by
    simp only [hd, hc]
    ring
  have key : ∃ s : ℝ, ∀ᶠ δ in 𝓝[>] 0, ∀ E ∈ Ioc E₀ (E₀ + δ), 0 < s * d E := by
    rcases eq_or_ne (d E₀) 0 with h | h
    · refine ⟨c, Eventually.of_forall fun δ E hE => ?_⟩
      rw [lin E, h, zero_add, ← mul_assoc]
      exact mul_pos (mul_self_pos.2 c0) (sub_pos.2 hE.1)
    · refine ⟨d E₀, ?_⟩
      have t : Tendsto (fun δ : ℝ => |d E₀ * c| * δ) (𝓝[>] 0) (𝓝 0) := by
        have := (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul |d E₀ * c|
        rw [mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      filter_upwards [t.eventually_lt_const (mul_self_pos.2 h)] with δ hδ E hE
      have h1 : |d E₀ * c * (E - E₀)| ≤ |d E₀ * c| * δ := by
        rw [abs_mul, abs_of_pos (sub_pos.2 hE.1)]
        exact mul_le_mul_of_nonneg_left (by linarith [hE.2]) (abs_nonneg _)
      have h2 := (abs_le.1 h1).1
      rw [lin E, mul_add, ← mul_assoc]
      linarith
  obtain ⟨s, hs⟩ := key
  refine ⟨s, hs.mono fun δ h E hE => ?_⟩
  have hsd := h E hE
  have hxy : (E - μL) / TL ≠ (E - μR) / TR := fun e => by
    rw [hd] at hsd
    simp only [e, sub_self, mul_zero, lt_irrefl] at hsd
  have pos := fermi_sub_mul_sub_pos hxy
  have h2 := mul_pos hsd pos
  refine pos_of_mul_pos_left (b := d E ^ 2) ?_ (sq_nonneg _)
  refine h2.trans_eq ?_
  simp only [reservoirOccupation, hd]
  ring

/-- For a function `g` with one sign just above `a`, the mean of `E - a` with the weight `g` over
`[a, a + δ]` vanishes with the width `δ`. -/
private theorem tendsto_mean_sub {g : ℝ → ℝ} (cont : Continuous g) {a s : ℝ}
    (hs : ∀ᶠ δ in 𝓝[>] 0, ∀ E ∈ Ioc a (a + δ), 0 < s * g E) :
    Tendsto (fun δ => (∫ E in a..a + δ, (E - a) * g E) / ∫ E in a..a + δ, g E)
      (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
  filter_upwards [hs, self_mem_nhdsWithin] with δ hδ (δ0 : 0 < δ)
  have le : a ≤ a + δ := by linarith
  have pos : 0 < ∫ E in a..a + δ, s * g E :=
    intervalIntegral_pos_of_pos_on ((cont.const_mul s).intervalIntegrable _ _)
      (fun E hE => hδ E (Ioo_subset_Ioc_self hE)) (by linarith)
  have nn : ∀ E ∈ Icc a (a + δ), 0 ≤ (E - a) * (s * g E)
      ∧ (E - a) * (s * g E) ≤ δ * (s * g E) := by
    intro E hE
    rcases hE.1.eq_or_lt with h | h
    · have := hδ (a + δ) ⟨by linarith, le_rfl⟩
      refine ⟨by rw [← h, sub_self, zero_mul], ?_⟩
      rw [← h, sub_self, zero_mul]
      have hg0 : 0 ≤ s * g a :=
        ge_of_tendsto ((cont.const_mul s).continuousWithinAt (s := Ioi a) (x := a))
          (by
            filter_upwards [Ioo_mem_nhdsGT (show a < a + δ by linarith)] with x hx
            exact (hδ x (Ioo_subset_Ioc_self hx)).le)
      exact mul_nonneg δ0.le hg0
    · have p := (hδ E ⟨h, hE.2⟩).le
      exact ⟨mul_nonneg (sub_nonneg.2 h.le) p,
        mul_le_mul_of_nonneg_right (by linarith [hE.2]) p⟩
  have i1 : IntervalIntegrable (fun E => (E - a) * (s * g E)) volume a (a + δ) :=
    (by fun_prop : Continuous fun E => (E - a) * (s * g E)).intervalIntegrable _ _
  have low : 0 ≤ ∫ E in a..a + δ, (E - a) * (s * g E) :=
    integral_nonneg le fun E hE => (nn E hE).1
  have up : ∫ E in a..a + δ, (E - a) * (s * g E) ≤ δ * ∫ E in a..a + δ, s * g E := by
    rw [← intervalIntegral.integral_const_mul]
    exact integral_mono_on le i1 (((cont.const_mul s).const_mul δ).intervalIntegrable _ _)
      fun E hE => (nn E hE).2
  have s0 : s ≠ 0 := fun h => by
    simp [h] at pos
  have e : (∫ E in a..a + δ, (E - a) * g E) / (∫ E in a..a + δ, g E)
      = (∫ E in a..a + δ, (E - a) * (s * g E)) / ∫ E in a..a + δ, s * g E := by
    simp only [mul_left_comm _ s, intervalIntegral.integral_const_mul]
    rw [mul_div_mul_left _ _ s0]
  rw [e, Real.norm_of_nonneg (div_nonneg low pos.le), id, div_le_iff₀ pos]
  exact up

/-- **The efficiency of a narrow band**: every electron carries the energy `E₀`, and
`P/J_L → (μ_R - μ_L)/(E₀ - μ_L)`. -/
theorem tendsto_efficiency_band (hne : TL ≠ TR) (hE : E₀ ≠ μL) :
    Tendsto (fun δ => thermoelectricPower (bandTransmission E₀ δ) μL TL μR TR
        / heatCurrent (bandTransmission E₀ δ) μL μL TL μR TR) (𝓝[>] 0)
      (𝓝 ((μR - μL) / (E₀ - μL))) := by
  set g := fun E => reservoirOccupation μL TL E - reservoirOccupation μR TR E with hg
  have cont : Continuous g := continuous_occupation_sub
  have cont' : Continuous fun E => (E - E₀) * g E := by fun_prop
  obtain ⟨s, hs⟩ := eventually_sign (μL := μL) (μR := μR) hne E₀
  have mean := tendsto_mean_sub cont hs
  have h := (tendsto_const_nhds (x := μR - μL)).div (mean.const_add (E₀ - μL))
    (by rw [add_zero]; exact sub_ne_zero.2 hE)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [hs, self_mem_nhdsWithin] with δ hδ (δ0 : 0 < δ)
  have pos : 0 < ∫ E in E₀..E₀ + δ, s * g E :=
    intervalIntegral_pos_of_pos_on ((cont.const_mul s).intervalIntegrable _ _)
      (fun E hE => hδ E (Ioo_subset_Ioc_self hE)) (by linarith)
  have I0 : ∫ E in E₀..E₀ + δ, g E ≠ 0 := fun h => by
    rw [intervalIntegral.integral_const_mul, h, mul_zero] at pos
    exact lt_irrefl _ pos
  have split : ∫ E in E₀..E₀ + δ, (E - μL) * g E
      = (E₀ - μL) * (∫ E in E₀..E₀ + δ, g E) + ∫ E in E₀..E₀ + δ, (E - E₀) * g E := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((cont.const_mul _).intervalIntegrable _ _)
        (cont'.intervalIntegrable _ _)]
    exact integral_congr fun E _ => by ring
  have e : E₀ - μL + (∫ E in E₀..E₀ + δ, (E - E₀) * g E) / (∫ E in E₀..E₀ + δ, g E)
      = (∫ E in E₀..E₀ + δ, (E - μL) * g E) / ∫ E in E₀..E₀ + δ, g E := by
    rw [split, add_div, mul_div_cancel_right₀ _ I0]
  have h2π : (2 * π)⁻¹ ≠ 0 := inv_ne_zero two_pi_pos.ne'
  rw [Pi.div_apply, thermoelectricPower_band δ0.le, heatCurrent_band δ0.le, e, div_div_eq_mul_div,
    mul_left_comm, mul_div_mul_left _ _ h2π]

/-- The efficiency of the narrow band is Carnot's exactly at the energy where both reservoirs have
the same occupation. -/
theorem eq_carnot_iff_band (hL : 0 < TL) (hR : 0 < TR) (hE : E₀ ≠ μL) :
    (μR - μL) / (E₀ - μL) = 1 - TR / TL ↔ (E₀ - μL) / TL = (E₀ - μR) / TR := by
  rw [one_sub_div hL.ne', div_eq_div_iff (sub_ne_zero.2 hE) hL.ne',
    div_eq_div_iff hL.ne' hR.ne']
  constructor <;> intro h <;> linear_combination h

/-- The power per width of the band. -/
theorem tendsto_thermoelectricPower_band_div (μL μR TL TR E₀ : ℝ) :
    Tendsto (fun δ => thermoelectricPower (bandTransmission E₀ δ) μL TL μR TR / δ) (𝓝[>] 0)
      (𝓝 ((μR - μL) * (2 * π)⁻¹
        * (reservoirOccupation μL TL E₀ - reservoirOccupation μR TR E₀))) := by
  have h := (tendsto_average (continuous_occupation_sub (μL := μL) (TL := TL) (μR := μR)
    (TR := TR)) E₀).const_mul ((μR - μL) * (2 * π)⁻¹)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (δ0 : 0 < δ)
  rw [thermoelectricPower_band δ0.le]
  ring

/-- **At Carnot's efficiency the power vanishes**, even relative to the width of the band. -/
theorem tendsto_thermoelectricPower_band_div_zero
    (h : (E₀ - μL) / TL = (E₀ - μR) / TR) :
    Tendsto (fun δ => thermoelectricPower (bandTransmission E₀ δ) μL TL μR TR / δ) (𝓝[>] 0)
      (𝓝 0) := by
  have t := tendsto_thermoelectricPower_band_div μL μR TL TR E₀
  simp only [reservoirOccupation, h, sub_self, mul_zero] at t
  exact t

/-- **The law of Wiedemann and Franz fails for a narrow band**: `K/(T L 0) → 0`, while it is
`π²/3` for a transmission that does not depend on the energy. -/
theorem tendsto_openHeatConductance_band_div (E₀ μ : ℝ) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun δ => openHeatConductance (bandTransmission E₀ δ) μ T
        / (T * transportCoefficient (bandTransmission E₀ δ) μ T 0)) (𝓝[>] 0) (𝓝 0) := by
  have bound : Tendsto (fun δ : ℝ => δ ^ 2 / T ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun δ : ℝ => δ ^ 2 / T ^ 2) (𝓝 0) (𝓝 (0 ^ 2 / T ^ 2)) :=
      (tendsto_id.pow 2).div_const _
    rw [zero_pow two_ne_zero, zero_div] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ bound
  filter_upwards [self_mem_nhdsWithin] with δ (δ0 : 0 < δ)
  have hm := measurable_bandTransmission E₀ δ
  have h0 := bandTransmission_nonneg E₀ δ
  have h1 := bandTransmission_le_one E₀ δ
  have a0 : 0 < transportCoefficient (bandTransmission E₀ δ) μ T 0 := by
    refine transportCoefficient_zero_pos hm h0 h1 ?_ μ hT
    have h : Icc E₀ (E₀ + δ) ⊆ {E | 0 < bandTransmission E₀ δ E} := fun E hE => by
      simp [bandTransmission, hE]
    refine lt_of_lt_of_le ?_ (measure_mono h)
    rw [volume_Icc, add_sub_cancel_left]
    exact ENNReal.ofReal_pos.2 δ0
  have K0 := openHeatConductance_nonneg hm h0 h1 (μ := μ) hT
  set a := transportCoefficient (bandTransmission E₀ δ) μ T 0 with ha
  set b := transportCoefficient (bandTransmission E₀ δ) μ T 1 with hb
  set c := transportCoefficient (bandTransmission E₀ δ) μ T 2 with hc
  have shift : ∀ x, ∫ E, bandTransmission E₀ δ E * (E - μ - x) ^ 2
      * (fermiWeight ((E - μ) / T) / T)
        ≤ ∫ E, δ ^ 2 * (bandTransmission E₀ δ E * (E - μ) ^ 0
          * (fermiWeight ((E - μ) / T) / T)) → x = E₀ - μ → c - b ^ 2 / a ≤ δ ^ 2 * a := by
    intro x h hx
    have s := (transportCoefficient_shift hm h0 h1 μ x hT).1
    have e0 : (2 * π)⁻¹ * ∫ E, bandTransmission E₀ δ E * (E - μ) ^ 0
        * (fermiWeight ((E - μ) / T) / T) = a := by rw [ha, transportCoefficient]
    have h' := mul_le_mul_of_nonneg_left h (inv_nonneg.2 two_pi_pos.le)
    rw [s, MeasureTheory.integral_const_mul, mul_left_comm (2 * π)⁻¹, e0, ← hb, ← hc] at h'
    refine le_trans ?_ h'
    have e : a * (x * x) + -2 * b * x + c = c - b ^ 2 / a + a * (x - b / a) ^ 2 := by
      have := a0.ne'
      field_simp
      ring
    rw [e]
    exact le_add_of_nonneg_right (mul_nonneg a0.le (sq_nonneg _))
  have key : c - b ^ 2 / a ≤ δ ^ 2 * a := by
    refine shift (E₀ - μ) ?_ rfl
    refine integral_mono (transportCoefficient_shift hm h0 h1 μ _ hT).2
      ((integrable_transportCoefficient hm h0 h1 μ hT 0).const_mul _) fun E => ?_
    have w : 0 ≤ fermiWeight ((E - μ) / T) / T := div_nonneg (fermiWeight_pos _).le hT.le
    by_cases hE : E ∈ Icc E₀ (E₀ + δ)
    · have e : E - μ - (E₀ - μ) = E - E₀ := by ring
      have h : (E - E₀) ^ 2 ≤ δ ^ 2 :=
        pow_le_pow_left₀ (sub_nonneg.2 hE.1) (by linarith [hE.2]) 2
      simp only [bandTransmission, indicator_of_mem hE, one_mul, pow_zero, e]
      exact mul_le_mul_of_nonneg_right h w
    · simp [bandTransmission, hE]
  rw [Real.norm_of_nonneg (div_nonneg K0 (mul_nonneg hT.le a0.le)), openHeatConductance, ← ha,
    ← hb, ← hc, div_div, div_le_div_iff₀ (mul_pos hT (mul_pos hT a0)) (pow_pos hT 2)]
  have := mul_le_mul_of_nonneg_right key (sq_nonneg T)
  linear_combination this

end PhysicsMath.StatisticalMechanics.QuantumTransport
