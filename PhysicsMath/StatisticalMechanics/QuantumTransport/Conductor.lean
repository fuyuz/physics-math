module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import PhysicsMath.Mathematics.FermiDifferences
public import PhysicsMath.StatisticalMechanics.QuantumTransport.Noise

/-!
# A conductor between two reservoirs

The incoming electrons of the two leads are in equilibrium, with Fermi's distribution of chemical
potential and temperature `μ_L, T_L` and `μ_R, T_R`, and the conductor transmits an electron of
the energy `E` with the probability `𝒯(E)`. The integrals of Landauer and Büttiker
(`WavePackets`, `Noise`) over the whole line are studied here. Charge, `ħ` and `k_B` are `1`, so
`1/(2π)` is the **quantum of conductance** `e²/h`.

## Physical assumptions
Those of `WavePackets`, with the incoming electrons of each lead in equilibrium (an input that
describes the reservoirs) and a band that is much wider than the window between the Fermi
functions (`tendsto_intervalIntegral_landauerCurrent`).

Not covered: interactions of the electrons; inelastic scattering; the voltage drop inside the
conductor, and any dependence of `𝒯` on the voltage or the temperature. For the thermoelectric
coefficients and engines see `Thermoelectric/`.

## Main definitions
- `landauerCurrent`, `heatCurrent`, `entropyProduction`, `contactNoise`

## Main results
- `landauerCurrent_const`: `I = 𝒯 V / (2π)` for every temperature and voltage
- `tendsto_deriv_landauerCurrent`: `dI/dV → 𝒯(μ) / (2π)` for `V → 0`, `T → 0`
- `landauerCurrent_mul_sub_nonneg`, `entropyProduction_nonneg`: the second law
- `contactNoise_eq`, `contactNoise_equilibrium`, `tendsto_contactNoise_zero_temperature`: thermal
  noise (Johnson, Nyquist) and shot noise
- `tendsto_bandNoise_contactNoise`: `contactNoise` is the limit of Büttiker's noise of a
  `ScatteringSystem` whose band widens
- `heatCurrent_const`, `hasDerivAt_heatCurrent_const`: the law of Wiedemann and Franz,
  `κ = (π²/3) T G`

## References
- R. Landauer, *Spatial variation of currents and fields due to localized scatterers in metallic
  conduction*, IBM J. Res. Dev. **1**, 223 (1957)
- J. B. Johnson, *Thermal agitation of electricity in conductors*, Phys. Rev. **32**, 97 (1928)
- H. Nyquist, *Thermal agitation of electric charge in conductors*, Phys. Rev. **32**, 110 (1928)
- M. Büttiker, *Scattering theory of current and intensity noise correlations in conductors and
  wave guides*, Phys. Rev. B **46**, 12485 (1992)
- B. J. van Wees et al., *Quantized conductance of point contacts in a two-dimensional electron
  gas*, Phys. Rev. Lett. **60**, 848 (1988)
-/

@[expose] public section

open MeasureTheory Filter Finset Real PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.QuantumTransport

/-- Fermi's distribution of the electrons of a reservoir with chemical potential `μ` and
temperature `T`. -/
noncomputable def reservoirOccupation (μ T E : ℝ) : ℝ := fermi ((E - μ) / T)

/-- The **Landauer current** from the left to the right reservoir. -/
noncomputable def landauerCurrent (𝒯 : ℝ → ℝ) (μL TL μR TR : ℝ) : ℝ :=
  (2 * π)⁻¹ * ∫ E, 𝒯 E * (reservoirOccupation μL TL E - reservoirOccupation μR TR E)

/-- The current of the energy `E - ν` from the left to the right reservoir: for `ν = μ_R` the heat
that enters the right reservoir, for `ν = μ_L` the heat that leaves the left one. -/
noncomputable def heatCurrent (𝒯 : ℝ → ℝ) (ν μL TL μR TR : ℝ) : ℝ :=
  (2 * π)⁻¹ * ∫ E, (E - ν) * 𝒯 E
    * (reservoirOccupation μL TL E - reservoirOccupation μR TR E)

/-- The **entropy production**: the entropy that the right reservoir gains by the heat that enters
it, minus what the left one loses. -/
noncomputable def entropyProduction (𝒯 : ℝ → ℝ) (μL TL μR TR : ℝ) : ℝ :=
  heatCurrent 𝒯 μR μL TL μR TR / TR - heatCurrent 𝒯 μL μL TL μR TR / TL

/-- The **noise** of a contact with channels of constant transmission `τ n`: Büttiker's integral
of `noise_two_leads` for every channel. -/
noncomputable def contactNoise {ι : Type*} [Fintype ι] (τ : ι → ℝ) (μL μR T : ℝ) : ℝ :=
  (2 * π)⁻¹ * ∫ E, ∑ n,
    (τ n * (reservoirOccupation μL T E * (1 - reservoirOccupation μL T E)
        + reservoirOccupation μR T E * (1 - reservoirOccupation μR T E))
      + τ n * (1 - τ n) * (reservoirOccupation μL T E - reservoirOccupation μR T E) ^ 2)

variable {𝒯 : ℝ → ℝ} {μL μR TL TR T : ℝ}

/-- The integrands of the currents are integrable. -/
theorem integrable_mul_reservoirOccupation_sub (hm : Measurable 𝒯) (h0 : ∀ E, 0 ≤ 𝒯 E)
    (h1 : ∀ E, 𝒯 E ≤ 1) (a b μL μR : ℝ) (hL : 0 < TL) (hR : 0 < TR) :
    Integrable fun E => (a + b * E) * 𝒯 E
      * (reservoirOccupation μL TL E - reservoirOccupation μR TR E) := by
  refine ((integrable_mul_fermi_sub a b μL μR hL hR).bdd_mul (c := 1) hm.aestronglyMeasurable
    (Eventually.of_forall fun E => ?_)).congr (Eventually.of_forall fun E => ?_)
  · rw [Real.norm_of_nonneg (h0 E)]
    exact h1 E
  · simp only [reservoirOccupation]
    ring

/-- The band integrals of a two-lead conductor tend to `landauerCurrent` as the band widens. -/
theorem tendsto_intervalIntegral_landauerCurrent (hm : Measurable 𝒯) (h0 : ∀ E, 0 ≤ 𝒯 E)
    (h1 : ∀ E, 𝒯 E ≤ 1) (μL μR : ℝ) (hL : 0 < TL) (hR : 0 < TR) :
    Tendsto (fun W => (2 * π)⁻¹ * ∫ E in -W..W,
        𝒯 E * (reservoirOccupation μL TL E - reservoirOccupation μR TR E)) atTop
      (𝓝 (landauerCurrent 𝒯 μL TL μR TR)) := by
  have h := integrable_mul_reservoirOccupation_sub hm h0 h1 1 0 μL μR hL hR
  simp only [zero_mul, add_zero, one_mul] at h
  exact (intervalIntegral_tendsto_integral h tendsto_neg_atTop_atBot tendsto_id).const_mul _

/-! ### The quantum of conductance -/

/-- **The quantum of conductance**: for a transmission that does not depend on the energy,
`I = 𝒯 (μ_L - μ_R) / (2π)`, at all temperatures. With `M` open channels, `𝒯 = M`. -/
theorem landauerCurrent_const (τ μL μR : ℝ) (hL : 0 < TL) (hR : 0 < TR) :
    landauerCurrent (fun _ => τ) μL TL μR TR = τ * (μL - μR) / (2 * π) := by
  simp only [landauerCurrent, reservoirOccupation]
  rw [integral_const_mul, integral_fermi_sub _ _ hL hR]
  ring

private theorem hasDerivAt_landauerCurrent (hm : Measurable 𝒯) (h0 : ∀ E, 0 ≤ 𝒯 E)
    (h1 : ∀ E, 𝒯 E ≤ 1) (μ V₀ : ℝ) (hT : 0 < T) :
    HasDerivAt (fun V => landauerCurrent 𝒯 (μ + V) T μ T)
      ((2 * π)⁻¹ * ∫ x, 𝒯 (μ + V₀ + T * x) * fermiWeight x) V₀ := by
  have hT0 := hT.ne'
  set F : ℝ → ℝ → ℝ := fun V E =>
    𝒯 E * (reservoirOccupation (μ + V) T E - reservoirOccupation μ T E) with hF
  set F' : ℝ → ℝ → ℝ := fun V E => 𝒯 E * (fermiWeight ((E - (μ + V)) / T) / T) with hF'
  have hFint : ∀ V, Integrable (F V) := fun V => by
    have h := integrable_mul_reservoirOccupation_sub hm h0 h1 1 0 (μ + V) μ hT hT
    simpa only [zero_mul, add_zero, one_mul] using h
  have hFm : ∀ V, AEStronglyMeasurable (F' V) := fun V => by
    refine (hm.mul (Measurable.div_const ?_ _)).aestronglyMeasurable
    exact continuous_fermiWeight.measurable.comp ((measurable_id.sub_const _).div_const _)
  set bound : ℝ → ℝ := fun E => exp (1 / T) / T * exp (-|(E - (μ + V₀)) / T|) with hbound
  have hb : Integrable bound := by
    have h : Integrable fun y : ℝ => exp (-|y|) := by
      refine integrable_of_abs_le_expWeight
        (continuous_exp.comp continuous_abs.neg).aestronglyMeasurable (K := 1) (n := 0)
        fun y => ?_
      rw [abs_of_pos (exp_pos _), pow_zero, one_mul, one_mul]
    exact ((h.comp_div hT0).comp_sub_right (μ + V₀)).const_mul _
  have hdiff : ∀ E V, HasDerivAt (fun V => F V E) (F' V E) V := by
    intro E V
    have hy : HasDerivAt (fun V => (E - (μ + V)) / T) (-1 / T) V :=
      (((hasDerivAt_id' V).const_add μ).const_sub E).div_const T
    have h := (((hasDerivAt_fermi _).comp V hy).sub_const
      (reservoirOccupation μ T E)).const_mul (𝒯 E)
    refine h.congr_deriv ?_
    rw [hF']
    ring
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (x₀ := V₀) (s := Metric.ball V₀ 1) (bound := bound) (Metric.ball_mem_nhds _ one_pos)
    (Eventually.of_forall fun V => (hFint V).aestronglyMeasurable) (hFint V₀) (hFm V₀)
    (Eventually.of_forall fun E V hV => ?_) hb
    (Eventually.of_forall fun E V _ => hdiff E V)
  · have h := key.2.const_mul (2 * π)⁻¹
    have hsub : ∫ E, F' V₀ E = ∫ x, 𝒯 (μ + V₀ + T * x) * fermiWeight x := by
      have e : (fun x => 𝒯 (μ + V₀ + T * x) * fermiWeight x)
          = fun x => T * F' V₀ (T * x + (μ + V₀)) := by
        funext x
        rw [hF']
        dsimp only
        rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hT0, add_comm (T * x)]
        field_simp
      rw [e, integral_const_mul, Measure.integral_comp_mul_left
        (fun y => F' V₀ (y + (μ + V₀))), integral_add_right_eq_self (F' V₀), abs_inv,
        abs_of_pos hT, smul_eq_mul, mul_inv_cancel_left₀ hT0]
    rw [hsub] at h
    exact h
  · rw [hF', hbound]
    dsimp only
    rw [Real.norm_of_nonneg (mul_nonneg (h0 E) (div_nonneg (fermiWeight_pos _).le hT.le)),
      div_mul_eq_mul_div]
    refine (mul_le_of_le_one_left (div_nonneg (fermiWeight_pos _).le hT.le) (h1 E)).trans
      (div_le_div_of_nonneg_right ((fermiWeight_le_exp_neg_abs _).trans ?_) hT.le)
    rw [← exp_add, exp_le_exp]
    have h : |(E - (μ + V₀)) / T| - |(E - (μ + V)) / T| ≤ 1 / T := by
      refine (abs_sub_abs_le_abs_sub _ _).trans ?_
      have e : (E - (μ + V₀)) / T - (E - (μ + V)) / T = (V - V₀) / T := by ring
      rw [e, abs_div, abs_of_pos hT]
      exact div_le_div_of_nonneg_right (mem_ball_iff_norm.1 hV).le hT.le
    linarith

/-- **The differential conductance at low voltage and temperature** is the transmission at the
Fermi energy: `dI/dV → 𝒯(μ) / (2π)` for `V → 0` and `T → 0`. -/
theorem tendsto_deriv_landauerCurrent (hm : Measurable 𝒯) (h0 : ∀ E, 0 ≤ 𝒯 E)
    (h1 : ∀ E, 𝒯 E ≤ 1) {μ : ℝ} (hc : ContinuousAt 𝒯 μ) :
    Tendsto (fun p : ℝ × ℝ => deriv (fun V => landauerCurrent 𝒯 (μ + V) p.2 μ p.2) p.1)
      (𝓝 0 ×ˢ 𝓝[>] 0) (𝓝 (𝒯 μ / (2 * π))) := by
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 0 ×ˢ 𝓝[>] 0, 0 < p.2 :=
    tendsto_snd.eventually self_mem_nhdsWithin
  have hlim : Tendsto (fun p : ℝ × ℝ => ∫ x, 𝒯 (μ + p.1 + p.2 * x) * fermiWeight x)
      (𝓝 0 ×ˢ 𝓝[>] 0) (𝓝 (∫ x, 𝒯 μ * fermiWeight x)) := by
    have hw : Integrable fermiWeight := by simpa using integrable_pow_mul_fermiWeight 0
    refine tendsto_integral_filter_of_dominated_convergence fermiWeight
      (Eventually.of_forall fun p => ?_) (Eventually.of_forall fun p => ?_) hw
      (Eventually.of_forall fun x => ?_)
    · exact ((hm.comp (measurable_const.add (measurable_id.const_mul _))).mul
        continuous_fermiWeight.measurable).aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (mul_nonneg (h0 _) (fermiWeight_pos _).le)]
      exact mul_le_of_le_one_left (fermiWeight_pos _).le (h1 _)
    · have h : Tendsto (fun p : ℝ × ℝ => μ + p.1 + p.2 * x) (𝓝 0 ×ˢ 𝓝[>] 0) (𝓝 μ) := by
        have h2 : Tendsto (fun p : ℝ × ℝ => p.2) (𝓝 0 ×ˢ 𝓝[>] 0) (𝓝 0) :=
          tendsto_snd.mono_right nhdsWithin_le_nhds
        have h3 := ((tendsto_fst (f := 𝓝 (0 : ℝ)) (g := 𝓝[>] (0 : ℝ))).const_add μ).add
          (h2.mul_const x)
        simpa using h3
      exact (hc.tendsto.comp h).mul_const _
  rw [integral_const_mul, integral_fermiWeight, mul_one] at hlim
  have h := hlim.const_mul (2 * π)⁻¹
  rw [inv_mul_eq_div] at h
  refine h.congr' ?_
  filter_upwards [hev] with p hp
  exact (hasDerivAt_landauerCurrent hm h0 h1 μ p.1 hp).deriv.symm

/-! ### The second law -/

/-- At equal temperatures the current flows from the higher chemical potential to the lower one:
`I V ≥ 0`. -/
theorem landauerCurrent_mul_sub_nonneg (h0 : ∀ E, 0 ≤ 𝒯 E) (μL μR : ℝ) (hT : 0 < T) :
    0 ≤ landauerCurrent 𝒯 μL T μR T * (μL - μR) := by
  rw [landauerCurrent, mul_assoc, ← integral_mul_const]
  refine mul_nonneg (inv_nonneg.2 two_pi_pos.le) (integral_nonneg fun E => ?_)
  have h := fermi_sub_mul_sub_nonneg ((E - μL) / T) ((E - μR) / T)
  have e : (E - μR) / T - (E - μL) / T = (μL - μR) / T := by ring
  rw [e, ← mul_div_assoc] at h
  have h' := mul_nonneg (h0 E) (mul_nonneg h hT.le)
  rw [div_mul_cancel₀ _ hT.ne', ← mul_assoc] at h'
  exact h'

/-- The entropy production as one integral. -/
theorem entropyProduction_eq_integral (hm : Measurable 𝒯) (h0 : ∀ E, 0 ≤ 𝒯 E)
    (h1 : ∀ E, 𝒯 E ≤ 1) (μL μR : ℝ) (hL : 0 < TL) (hR : 0 < TR) :
    entropyProduction 𝒯 μL TL μR TR = (2 * π)⁻¹ * ∫ E,
      𝒯 E * ((reservoirOccupation μL TL E - reservoirOccupation μR TR E)
        * ((E - μR) / TR - (E - μL) / TL)) := by
  have hint : ∀ ν c : ℝ, Integrable fun E => (E - ν) * 𝒯 E
      * (reservoirOccupation μL TL E - reservoirOccupation μR TR E) / c := by
    intro ν c
    have h := integrable_mul_reservoirOccupation_sub hm h0 h1 (-ν) 1 μL μR hL hR
    simp only [one_mul, neg_add_eq_sub] at h
    exact h.div_const c
  rw [entropyProduction, heatCurrent, heatCurrent, mul_div_assoc, mul_div_assoc, ← mul_sub,
    ← integral_div, ← integral_div, ← integral_sub (hint μR TR) (hint μL TL)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun E => ?_)
  ring

/-- **The second law**: the entropy production is not negative. -/
theorem entropyProduction_nonneg (hm : Measurable 𝒯) (h0 : ∀ E, 0 ≤ 𝒯 E)
    (h1 : ∀ E, 𝒯 E ≤ 1) (μL μR : ℝ) (hL : 0 < TL) (hR : 0 < TR) :
    0 ≤ entropyProduction 𝒯 μL TL μR TR := by
  rw [entropyProduction_eq_integral hm h0 h1 μL μR hL hR]
  exact mul_nonneg (inv_nonneg.2 two_pi_pos.le) (integral_nonneg fun E =>
    mul_nonneg (h0 E) (fermi_sub_mul_sub_nonneg _ _))

/-! ### Noise -/

/-- `f_L (1 - f_R) + f_R (1 - f_L) = coth (V / 2T) (f_L - f_R)`. -/
private theorem fermi_window (μL μR E : ℝ) (hT : 0 < T) (hV : μL - μR ≠ 0) :
    reservoirOccupation μL T E * (1 - reservoirOccupation μR T E)
        + reservoirOccupation μR T E * (1 - reservoirOccupation μL T E)
      = cosh ((μL - μR) / (2 * T)) / sinh ((μL - μR) / (2 * T))
        * (reservoirOccupation μL T E - reservoirOccupation μR T E) := by
  set v := (μL - μR) / (2 * T) with hv
  set x := (E - μR) / T with hx
  have hxL : (E - μL) / T = x - 2 * v := by
    rw [hx, hv]
    field_simp
    ring
  have hv0 : v ≠ 0 := div_ne_zero hV (mul_ne_zero two_ne_zero hT.ne')
  have hs : exp v - exp (-v) ≠ 0 := by
    rw [sub_ne_zero, Ne, exp_eq_exp]
    exact fun h => hv0 (by linarith)
  have hexp : exp (x - 2 * v) = exp x * exp (-v) / exp v := by
    rw [← exp_add, ← exp_sub]
    congr 1
    ring
  have hb : exp x * exp (-v) + exp v ≠ 0 := by positivity
  have ha : exp x + 1 ≠ 0 := by positivity
  simp only [reservoirOccupation, fermi, hxL, ← hx, hexp, cosh_eq, sinh_eq]
  have hv' := (exp_pos v).ne'
  have hs' : -1 + exp v ^ 2 ≠ 0 := by
    intro h
    refine hs ?_
    rw [exp_neg, sub_eq_zero]
    refine mul_right_cancel₀ hv' ?_
    rw [inv_mul_cancel₀ hv', ← sq]
    linear_combination h
  rw [exp_neg] at hs hb ⊢
  field_simp
  linear_combination (-(exp x * (exp v ^ 2 + 1))) * inv_mul_cancel₀ hs'

/-- **The noise of a contact**: `(1/2π) [2T ∑ τ² + V coth (V/2T) ∑ τ (1 - τ)]` for `V ≠ 0`. -/
theorem contactNoise_eq {ι : Type*} [Fintype ι] (τ : ι → ℝ) (hT : 0 < T) (hV : μL - μR ≠ 0) :
    contactNoise τ μL μR T = (2 * π)⁻¹ * (2 * T * ∑ n, τ n ^ 2
      + (μL - μR) * (cosh ((μL - μR) / (2 * T)) / sinh ((μL - μR) / (2 * T)))
        * ∑ n, τ n * (1 - τ n)) := by
  set c := cosh ((μL - μR) / (2 * T)) / sinh ((μL - μR) / (2 * T)) with hc
  set th : ℝ → ℝ := fun E => reservoirOccupation μL T E * (1 - reservoirOccupation μL T E)
    + reservoirOccupation μR T E * (1 - reservoirOccupation μR T E) with hth
  set d : ℝ → ℝ := fun E => reservoirOccupation μL T E - reservoirOccupation μR T E with hd
  have hint : Integrable th :=
    (integrable_fermi_mul_one_sub μL hT.ne').add (integrable_fermi_mul_one_sub μR hT.ne')
  have hdint : Integrable d := integrable_fermi_sub μL μR hT hT
  have hthi : ∫ E, th E = 2 * T := by
    rw [hth, two_mul]
    exact (integral_add (integrable_fermi_mul_one_sub μL hT.ne')
      (integrable_fermi_mul_one_sub μR hT.ne')).trans (congrArg₂ (· + ·)
        (integral_fermi_mul_one_sub μL hT) (integral_fermi_mul_one_sub μR hT))
  have hdi : ∫ E, d E = μL - μR := integral_fermi_sub μL μR hT hT
  have hpt : ∀ E, ∑ n, (τ n * th E + τ n * (1 - τ n) * d E ^ 2)
      = (∑ n, τ n ^ 2) * th E + c * (∑ n, τ n * (1 - τ n)) * d E := by
    intro E
    have h := fermi_window μL μR E hT hV
    rw [← hc] at h
    have h2 : d E ^ 2 = c * d E - th E := by
      rw [hd, hth]
      dsimp only
      linear_combination h
    rw [sum_mul, mul_sum, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    rw [h2]
    ring
  change (2 * π)⁻¹ * ∫ E, ∑ n, (τ n * th E + τ n * (1 - τ n) * d E ^ 2) = _
  simp only [hpt]
  rw [integral_add (hint.const_mul _) (hdint.const_mul _), integral_const_mul,
    integral_const_mul, hthi, hdi]
  ring

/-- **The thermal noise of Johnson and Nyquist**: in equilibrium the noise is `2 T G` with the
conductance `G = ∑ τ / (2π)`. -/
theorem contactNoise_equilibrium {ι : Type*} [Fintype ι] (τ : ι → ℝ) (μ : ℝ) (hT : 0 < T) :
    contactNoise τ μ μ T = 2 * T * ((∑ n, τ n) / (2 * π)) := by
  have h : ∀ E, ∑ n, (τ n * (reservoirOccupation μ T E * (1 - reservoirOccupation μ T E)
          + reservoirOccupation μ T E * (1 - reservoirOccupation μ T E))
        + τ n * (1 - τ n) * (reservoirOccupation μ T E - reservoirOccupation μ T E) ^ 2)
      = (2 * ∑ n, τ n) * (fermi ((E - μ) / T) * (1 - fermi ((E - μ) / T))) := by
    intro E
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun n _ => ?_
    rw [reservoirOccupation, sub_self]
    ring
  simp only [contactNoise, h]
  rw [integral_const_mul, integral_fermi_mul_one_sub _ hT]
  ring

/-- **Shot noise**: at zero temperature the noise is `|V| ∑ τ (1 - τ) / (2π)`. For one channel it
is smaller than Poisson's value `|I| = τ |V| / (2π)` by the factor `1 - τ`. -/
theorem tendsto_contactNoise_zero_temperature {ι : Type*} [Fintype ι] (τ : ι → ℝ) (μL μR : ℝ) :
    Tendsto (fun T => contactNoise τ μL μR T) (𝓝[>] 0)
      (𝓝 (|μL - μR| * (∑ n, τ n * (1 - τ n)) / (2 * π))) := by
  by_cases hV : μL - μR = 0
  · obtain rfl : μL = μR := sub_eq_zero.1 hV
    have h : Tendsto (fun T : ℝ => 2 * T * ((∑ n, τ n) / (2 * π))) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun T : ℝ => 2 * T * ((∑ n, τ n) / (2 * π)) := by fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      rwa [mul_zero, zero_mul] at this
    rw [sub_self, abs_zero, zero_mul, zero_div]
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with T hT
    exact (contactNoise_equilibrium τ μL hT).symm
  have hcoth : Tendsto (fun T => (μL - μR)
      * (cosh ((μL - μR) / (2 * T)) / sinh ((μL - μR) / (2 * T)))) (𝓝[>] 0)
      (𝓝 |μL - μR|) := by
    have habs : ∀ V T : ℝ, V * (cosh (V / (2 * T)) / sinh (V / (2 * T)))
        = |V| * (cosh (|V| / (2 * T)) / sinh (|V| / (2 * T))) := by
      intro V T
      rcases le_total 0 V with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, neg_div, cosh_neg, sinh_neg, div_neg, neg_mul_neg]
    have hy : Tendsto (fun T : ℝ => |μL - μR| / (2 * T)) (𝓝[>] 0) atTop := by
      have h := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop
        (half_pos (abs_pos.2 hV))
      refine h.congr fun T => ?_
      ring
    have h := (tendsto_cosh_div_sinh_atTop.comp hy).const_mul |μL - μR|
    rw [mul_one] at h
    exact h.congr fun T => (habs _ T).symm
  have h0 : Tendsto (fun T : ℝ => 2 * T * ∑ n, τ n ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun T : ℝ => 2 * T * ∑ n, τ n ^ 2 := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [mul_zero, zero_mul] at this
  have h := (h0.add (hcoth.mul_const (∑ n, τ n * (1 - τ n)))).const_mul (2 * π)⁻¹
  rw [zero_add, inv_mul_eq_div] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  exact (contactNoise_eq τ hT hV).symm

/-- **The noise of a wide band**: for conductors between two leads with the constant transmission
`τ` and reservoirs in equilibrium, Büttiker's noise per time of the band `[lo, hi]`
(`tendsto_chargeVariance_div`) tends to `contactNoise` for `lo → -∞` and `hi → ∞`. -/
theorem tendsto_bandNoise_contactNoise {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    (X : α → ScatteringSystem (Fin 2)) (hlo : Tendsto (fun a => (X a).lo) l atBot)
    (hhi : Tendsto (fun a => (X a).hi) l atTop) {τ : ℝ}
    (hτ : ∀ a E, (X a).transmission 1 0 E = τ)
    (hf0 : ∀ a E, (X a).f 0 E = reservoirOccupation μL T E)
    (hf1 : ∀ a E, (X a).f 1 E = reservoirOccupation μR T E) (hT : 0 < T) :
    Tendsto (fun a => (2 * π)⁻¹ * ∫ E in (X a).lo..(X a).hi, ∑ k, ∑ m,
        Complex.normSq ((X a).scatteringMatrixElement 1 E k m)
          * ((X a).f k E * (1 - (X a).f m E))) l
      (𝓝 (contactNoise (fun _ : Unit => τ) μL μR T)) := by
  have hint : Integrable fun E => ∑ _n : Unit,
      (τ * (reservoirOccupation μL T E * (1 - reservoirOccupation μL T E)
          + reservoirOccupation μR T E * (1 - reservoirOccupation μR T E))
        + τ * (1 - τ) * (reservoirOccupation μL T E - reservoirOccupation μR T E) ^ 2) := by
    have hd : Integrable fun E => reservoirOccupation μL T E - reservoirOccupation μR T E :=
      integrable_fermi_sub μL μR hT hT
    have hd2 : Integrable fun E =>
        (reservoirOccupation μL T E - reservoirOccupation μR T E) ^ 2 := by
      refine (hd.bdd_mul (c := 1) hd.aestronglyMeasurable
        (Eventually.of_forall fun E => ?_)).congr (Eventually.of_forall fun E => (sq _).symm)
      rw [Real.norm_eq_abs, abs_sub_le_iff]
      simp only [reservoirOccupation]
      constructor
      · linarith [fermi_le_one ((E - μL) / T), fermi_pos ((E - μR) / T)]
      · linarith [fermi_le_one ((E - μR) / T), fermi_pos ((E - μL) / T)]
    exact integrable_finsetSum _ fun _ _ =>
      (((integrable_fermi_mul_one_sub μL hT.ne').add
        (integrable_fermi_mul_one_sub μR hT.ne')).const_mul τ).add (hd2.const_mul _)
  rw [contactNoise]
  refine ((intervalIntegral_tendsto_integral hint hlo hhi).const_mul _).congr fun a => ?_
  congr 1
  refine intervalIntegral.integral_congr fun E _ => ?_
  simp only [(X a).noise_two_leads E, hτ, hf0, hf1, sum_const, card_univ, Fintype.card_unit,
    one_smul]

/-! ### Heat -/

/-- For a constant transmission and equal chemical potentials the heat current is
`τ π (T_L² - T_R²) / 12`. -/
theorem heatCurrent_const (τ μ : ℝ) (hL : 0 < TL) (hR : 0 < TR) :
    heatCurrent (fun _ => τ) μ μ TL μ TR = τ * π * (TL ^ 2 - TR ^ 2) / 12 := by
  have e : (fun E => (E - μ) * τ * (reservoirOccupation μ TL E - reservoirOccupation μ TR E))
      = fun E => τ * ((E - μ) * (fermi ((E - μ) / TL) - fermi ((E - μ) / TR))) := by
    funext E
    simp only [reservoirOccupation]
    ring
  rw [heatCurrent, e, integral_const_mul, integral_mul_fermi_sub μ hL hR]
  field_simp
  ring

/-- **The law of Wiedemann and Franz**: the heat conductance of a contact is `τ π T / 6`, that is
`(π²/3) T` times its electrical conductance `τ / (2π)`. -/
theorem hasDerivAt_heatCurrent_const (τ μ : ℝ) (hT : 0 < T) :
    HasDerivAt (fun T' => heatCurrent (fun _ => τ) μ μ T' μ T)
      (π ^ 2 / 3 * T * (τ / (2 * π))) T := by
  have h : HasDerivAt (fun T' : ℝ => τ * π * (T' ^ 2 - T ^ 2) / 12)
      (π ^ 2 / 3 * T * (τ / (2 * π))) T := by
    refine ((((hasDerivAt_pow 2 T).sub_const (T ^ 2)).const_mul (τ * π)).div_const
      12).congr_deriv ?_
    field_simp
    ring
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hT] with T' hT'
  exact heatCurrent_const τ μ hT' hT

end PhysicsMath.StatisticalMechanics.QuantumTransport
