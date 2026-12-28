module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import PhysicsMath.Mathematics.BoseIntegrals
public import PhysicsMath.StatisticalMechanics.IdealGases.HarmonicMode
public import PhysicsMath.Thermodynamics.StateFunctions.Radiation

/-!
# Black-body radiation: Planck's law and the Stefan–Boltzmann constant

Electromagnetic radiation in equilibrium in a large cavity at temperature `T = 1/β`. It is a
collection of independent harmonic modes (`HarmonicMode.lean`). In a large volume `V` the number of
modes with angular frequency between `ω` and `ω + dω`, both polarizations counted, is
`V ω²/(π² c³) dω`. This **density of modes is an input** here; for running waves in a periodic box
`CondensedMatter/LatticeVibrations/Light.lean` derives it by counting them in the limit of a large
box. The sums over the modes are accordingly integrals over `ω`: the energy density is the integral
of the mean energy of a mode, and `log Z` per volume is the integral of `log Z` of
a mode. `β`, `ħ`, `c` are positive.

## Physical assumptions
- The principle of maximum entropy (`GrandCanonical/Postulates.lean`).
- The energy levels `n ħω` of each mode and the density of modes, as inputs.
- The pressure is `T ∂ log Z/∂V`, and `log Z` is proportional to `V`.

## Main results
- `radiationEnergyDensity_eq`: **Planck's law** integrated, `u = π² T⁴/(15 ħ³ c³)`
- `radiationLogPartitionDensity_eq`: `log Z / V = π²/(45 (ħ c β)³)`
- `radiationPressure_eq`: `p = u/3`
- `isFundamentalRelation_radiation`: these quantities satisfy `dU = T dS - p dV`
- `radiation_stefanBoltzmann`: the constant in `u = a T⁴` of `StateFunctions/Radiation.lean` is
  `a = π²/(15 ħ³ c³)`
- `exists_isMaxOn_spectralEnergyDensity`: **Wien's displacement law**

## References
- L. D. Landau, E. M. Lifshitz, *Statistical Physics*, §63
-/

@[expose] public section

open Real MeasureTheory Set PhysicsMath.Mathematics
  PhysicsMath.Thermodynamics.StateFunctions

namespace PhysicsMath.StatisticalMechanics.IdealGases

/-- The number of modes of the radiation per volume and per angular frequency, `ω²/(π² c³)`. -/
noncomputable def photonModeDensity (c ω : ℝ) : ℝ :=
  ω ^ 2 / (π ^ 2 * c ^ 3)

/-- **Planck's spectrum**: the energy of the radiation per volume and per angular frequency, the
density of modes times the mean energy of a mode. -/
noncomputable def spectralEnergyDensity (ħ c β ω : ℝ) : ℝ :=
  photonModeDensity c ω * modeEnergy (ħ * ω) β

/-- The energy of the radiation per volume. -/
noncomputable def radiationEnergyDensity (ħ c β : ℝ) : ℝ :=
  ∫ ω in Ioi 0, spectralEnergyDensity ħ c β ω

/-- `log Z` of the radiation per volume: the density of modes times `log Z = -log (1 - exp (-β ħω))`
of a mode, integrated over the frequencies. -/
noncomputable def radiationLogPartitionDensity (ħ c β : ℝ) : ℝ :=
  ∫ ω in Ioi 0, photonModeDensity c ω * -log (1 - exp (-(β * (ħ * ω))))

/-- The pressure of the radiation, `p = T ∂ log Z/∂V = T (log Z / V)`. -/
noncomputable def radiationPressure (ħ c T : ℝ) : ℝ :=
  T * radiationLogPartitionDensity ħ c T⁻¹

/-- The **radiation constant** `a = π²/(15 ħ³ c³)`, in units with `k_B = 1`. -/
noncomputable def radiationConstant (ħ c : ℝ) : ℝ :=
  π ^ 2 / (15 * ħ ^ 3 * c ^ 3)

variable {ħ c β : ℝ}

theorem spectralEnergyDensity_eq (hħ : 0 < ħ) (hβ : 0 < β) {ω : ℝ} (hω : 0 < ω) :
    spectralEnergyDensity ħ c β ω
      = ħ / (π ^ 2 * c ^ 3 * (β * ħ) ^ 3) * ((β * ħ * ω) ^ 3 / (exp (β * ħ * ω) - 1)) := by
  rw [spectralEnergyDensity, modeEnergy_eq (mul_pos hħ hω) hβ, photonModeDensity, ← mul_assoc]
  have h1 := hβ.ne'
  have h2 := hħ.ne'
  field_simp

/-- **The energy density of black-body radiation** is `u = π²/(15 ħ³ c³) T⁴`. -/
theorem radiationEnergyDensity_eq (hħ : 0 < ħ) (c : ℝ) (hβ : 0 < β) :
    radiationEnergyDensity ħ c β = radiationConstant ħ c * β⁻¹ ^ 4 := by
  have hb : 0 < β * ħ := mul_pos hβ hħ
  rw [radiationEnergyDensity, setIntegral_congr_fun measurableSet_Ioi
    (fun ω hω => spectralEnergyDensity_eq (c := c) hħ hβ hω), integral_const_mul,
    integral_comp_mul_left_Ioi (fun x => x ^ 3 / (exp x - 1)) 0 hb, mul_zero,
    integral_cube_div_exp_sub_one, radiationConstant, smul_eq_mul]
  have h1 := hβ.ne'
  have h2 := hħ.ne'
  field_simp

/-- `log Z / V = π²/(45 (ħ c β)³)`. -/
theorem radiationLogPartitionDensity_eq (hħ : 0 < ħ) (c : ℝ) (hβ : 0 < β) :
    radiationLogPartitionDensity ħ c β = radiationConstant ħ c / 3 * β⁻¹ ^ 3 := by
  have hb : 0 < β * ħ := mul_pos hβ hħ
  have h1 := hβ.ne'
  have h2 := hħ.ne'
  have h : ∀ ω : ℝ, photonModeDensity c ω * -log (1 - exp (-(β * (ħ * ω))))
      = (π ^ 2 * c ^ 3 * (β * ħ) ^ 2)⁻¹
        * ((β * ħ * ω) ^ 2 * -log (1 - exp (-(β * ħ * ω)))) := fun ω => by
    rw [photonModeDensity, ← mul_assoc β ħ ω]
    field_simp
  rw [radiationLogPartitionDensity, setIntegral_congr_fun measurableSet_Ioi (fun ω _ => h ω),
    integral_const_mul,
    integral_comp_mul_left_Ioi (fun x => x ^ 2 * -log (1 - exp (-x))) 0 hb, mul_zero,
    integral_sq_mul_neg_log_one_sub_exp, radiationConstant, smul_eq_mul]
  field_simp
  ring

/-- **The pressure of radiation is a third of its energy density**, `p = u/3`. -/
theorem radiationPressure_eq (hħ : 0 < ħ) (c : ℝ) {T : ℝ} (hT : 0 < T) :
    radiationPressure ħ c T = radiationEnergyDensity ħ c T⁻¹ / 3 := by
  rw [radiationPressure, radiationLogPartitionDensity_eq hħ c (inv_pos.mpr hT),
    radiationEnergyDensity_eq hħ c (inv_pos.mpr hT), inv_inv]
  ring

/-! ### Thermodynamics of the radiation -/

/-- The entropy `S = β U + log Z` of the radiation, in coordinates `(T, V)`. -/
noncomputable def radiationEntropy (ħ c : ℝ) (x : ℝ × ℝ) : ℝ :=
  x.1⁻¹ * (radiationEnergyDensity ħ c x.1⁻¹ * x.2) + x.2 * radiationLogPartitionDensity ħ c x.1⁻¹

/-- `S = (4/3) a T³ V`. -/
theorem radiationEntropy_eq (hħ : 0 < ħ) (c : ℝ) {x : ℝ × ℝ} (hx : x ∈ positiveQuadrant) :
    radiationEntropy ħ c x = 4 / 3 * radiationConstant ħ c * x.1 ^ 3 * x.2 := by
  have hT : (0 : ℝ) < x.1 := hx.1
  rw [radiationEntropy, radiationEnergyDensity_eq hħ c (inv_pos.mpr hT),
    radiationLogPartitionDensity_eq hħ c (inv_pos.mpr hT), inv_inv]
  have := hT.ne'
  field_simp
  ring

/-- **The radiation is a thermodynamic system**: the temperature, pressure, volume, entropy and
internal energy obtained from the modes satisfy `dU = T dS - p dV` for `T, V > 0`. -/
theorem isFundamentalRelation_radiation (hħ : 0 < ħ) (c : ℝ) :
    IsFundamentalRelation positiveQuadrant Prod.fst (fun x => radiationPressure ħ c x.1) Prod.snd
      (radiationEntropy ħ c) (fun x => radiationEnergyDensity ħ c x.1⁻¹ * x.2) := by
  set a := radiationConstant ħ c with ha
  have hu : ∀ x ∈ positiveQuadrant, radiationEnergyDensity ħ c x.1⁻¹ * x.2
      = a * x.1 ^ 4 * x.2 := fun x hx => by
    rw [radiationEnergyDensity_eq hħ c (inv_pos.mpr hx.1), inv_inv]
  have hp : EqOn (fun x : ℝ × ℝ => radiationPressure ħ c x.1) (fun x => a / 3 * x.1 ^ 4)
      positiveQuadrant := fun x hx => by
    simp only [radiationPressure_eq hħ c hx.1, radiationEnergyDensity_eq hħ c (inv_pos.mpr hx.1),
      inv_inv, ← ha]
    ring
  refine ⟨isOpen_positiveQuadrant, contDiffOn_fst, ?_, contDiffOn_snd, ?_, fun x hx => ?_⟩
  · exact ((contDiff_const.mul (contDiff_fst.pow 4)).contDiffOn).congr hp
  · have h : ContDiffOn ℝ 1 (fun x : ℝ × ℝ => 4 / 3 * a * x.1 ^ 3 * x.2) positiveQuadrant :=
      ((contDiff_const.mul (contDiff_fst.pow 3)).mul contDiff_snd).contDiffOn
    exact h.congr fun x hx => radiationEntropy_eq hħ c hx
  · have hmem := isOpen_positiveQuadrant.mem_nhds hx
    have hU := (((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).pow 4).const_mul a).mul
      (hasFDerivAt_snd (𝕜 := ℝ) (p := x))
    have hS := (((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).pow 3).const_mul (4 / 3 * a)).mul
      (hasFDerivAt_snd (𝕜 := ℝ) (p := x))
    have hS' := hS.congr_of_eventuallyEq (f₁ := radiationEntropy ħ c)
      (Filter.eventuallyEq_of_mem hmem fun y hy => radiationEntropy_eq hħ c hy)
    refine (hU.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hmem hu)).congr_fderiv ?_
    have hpx : radiationPressure ħ c x.1 = a / 3 * x.1 ^ 4 := hp hx
    rw [hS'.fderiv, hpx, fderiv_snd]
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring

/-- **The Stefan–Boltzmann constant.** Thermodynamics gives `u = a T⁴` with an undetermined `a`
(`stefanBoltzmann`). For the radiation computed from its modes, `a = π²/(15 ħ³ c³)`. -/
theorem radiation_stefanBoltzmann (hħ : 0 < ħ) (c : ℝ) :
    ∃ k : ℝ, (∀ T, 0 < T → radiationEnergyDensity ħ c T⁻¹ = radiationConstant ħ c * T ^ 4) ∧
      ∀ x ∈ positiveQuadrant,
        radiationEntropy ħ c x = 4 / 3 * radiationConstant ħ c * x.1 ^ 3 * x.2 + k := by
  refine ⟨0, fun T hT => ?_, fun x hx => by rw [radiationEntropy_eq hħ c hx, add_zero]⟩
  rw [radiationEnergyDensity_eq hħ c (inv_pos.mpr hT), inv_inv]

/-! ### Wien's displacement law -/

/-- **Wien's displacement law**: Planck's spectrum is largest at the frequency `ω = x T/ħ`, where
`x` is the positive solution of `x = 3 (1 - exp (-x))`, between `log 3` and `3`. The frequency of
the maximum is proportional to the temperature. -/
theorem exists_isMaxOn_spectralEnergyDensity :
    ∃ x : ℝ, log 3 < x ∧ x < 3 ∧ x = 3 * (1 - exp (-x)) ∧
      ∀ ħ c β : ℝ, 0 < ħ → 0 < c → 0 < β →
        IsMaxOn (spectralEnergyDensity ħ c β) (Ioi 0) (x / (β * ħ)) := by
  obtain ⟨a, h1, h2, h3, -, hmax⟩ := exists_isMaxOn_cube_div_exp_sub_one
  have ha : 0 < a := (log_pos (by norm_num : (1 : ℝ) < 3)).trans h1
  refine ⟨a, h1, h2, h3, fun ħ c β hħ hc hβ ω (hω : 0 < ω) => ?_⟩
  have hb : 0 < β * ħ := mul_pos hβ hħ
  change spectralEnergyDensity ħ c β ω ≤ spectralEnergyDensity ħ c β (a / (β * ħ))
  rw [spectralEnergyDensity_eq hħ hβ hω, spectralEnergyDensity_eq hħ hβ (div_pos ha hb),
    mul_div_cancel₀ _ hb.ne']
  refine mul_le_mul_of_nonneg_left (hmax (mem_Ioi.mpr (mul_pos hb hω))) ?_
  have := pi_pos
  positivity

end PhysicsMath.StatisticalMechanics.IdealGases
