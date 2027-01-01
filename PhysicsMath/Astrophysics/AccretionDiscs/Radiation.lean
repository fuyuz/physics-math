module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import PhysicsMath.Astrophysics.AccretionDiscs.SteadyDisc
public import PhysicsMath.Astrophysics.RadiativeTransfer.Ray
public import PhysicsMath.Mathematics.BoseIntegrals
public import PhysicsMath.Relativity.BlackHoles.Rotating.LastStableOrbit

/-!
# The light of an accretion disc, and its efficiency

If each face of a steady disc radiates like a black body, the temperature follows from the heat of
the friction, and far outside it falls as `r^(-3/4)`. A disc with this power law at all radii has a
spectrum `∝ ω^(1/3)`. The efficiency `L/(Ṁc²)` is set by the inner edge.

## Physical assumptions
- A steady thin disc (`SteadyDisc.lean`).
- **Black surfaces** (an input): each face radiates `σ_SB T⁴` per area, and `σ_SB > 0` is the
  constant of Stefan and Boltzmann; the intensity at each frequency is Planck's `planckIntensity`,
  with `T` in units of energy.
- The inner edge of the disc around a black hole is the last stable circular orbit (an input).

## Main definitions
- `surfaceTemperature σSB q r`: the temperature of a black face that radiates `q(r)/2`

## Main results
- `IsSteadyDisc.surfaceTemperature_pow`: `T⁴ = (3 μ Ṁ/8π σ_SB r³)(1 - √(r₀/r))`
- `IsSteadyDisc.tendsto_surfaceTemperature`: far outside `T ∝ r^(-3/4)`
- `integral_planck_powerLawDisc`: **the spectrum `∝ ω^(1/3)`** of a disc with `T ∝ r^(-3/4)`
- `IsSteadyDisc.newtonian_efficiency`: `1/12` with Newton's gravity and `r₀ = 6 G M/c²`
- `schwarzschild_efficiency`: `1 - √(8/9)` from the energy of the last stable orbit of a black hole
  without rotation, which is less than `1/12`; `tendsto_extremal_efficiency`: `1 - 1/√3` for the
  orbits around an extremal hole

## Not covered
The inclination of the disc, the limb darkening and the colour of a real atmosphere, the inner and
outer edge in the spectrum, and a relativistic disc: the efficiencies of black holes are the
binding energies of the orbits, not solutions of relativistic disc equations.

## References
- N. I. Shakura, R. A. Sunyaev, *Black holes in binary systems. Observational appearance*,
  Astron. Astrophys. **24**, 337 (1973)
- J. E. Pringle, *Accretion discs in astrophysics*, Annu. Rev. Astron. Astrophys. **19**, 137 (1981)
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped Topology
open PhysicsMath.Astrophysics.RadiativeTransfer PhysicsMath.Relativity.BlackHoles
open PhysicsMath.StatisticalMechanics.IdealGases PhysicsMath.Mathematics

namespace PhysicsMath.Astrophysics.AccretionDiscs

variable {μ r r₀ Mdot σSB ħ c T₁ ω M : ℝ} {ν σ v q : ℝ → ℝ}

/-- The temperature of a disc with black faces that radiates the heat `q(r)` per area:
`2 σ_SB T⁴ = q`. -/
noncomputable def surfaceTemperature (σSB : ℝ) (q : ℝ → ℝ) (r : ℝ) : ℝ :=
  (q r / (2 * σSB)) ^ (4⁻¹ : ℝ)

/-- The two faces radiate the heat of the friction. -/
theorem two_mul_surfaceTemperature_pow (hσ : 0 < σSB) (hq : 0 ≤ q r) :
    2 * (σSB * surfaceTemperature σSB q r ^ 4) = q r := by
  have h : surfaceTemperature σSB q r ^ 4 = q r / (2 * σSB) :=
    rpow_inv_natCast_pow (n := 4) (div_nonneg hq (by positivity)) (by norm_num)
  rw [h]
  field_simp

/-- **The temperature of a steady disc**: `T⁴ = (3 μ Ṁ/8π σ_SB r³)(1 - √(r₀/r))`, which does not
depend on the viscosity. -/
theorem IsSteadyDisc.surfaceTemperature_pow (h : IsSteadyDisc μ r₀ Mdot ν σ v) (hμ : 0 < μ)
    (hM : 0 ≤ Mdot) (hσ : 0 < σSB) (hr : r₀ < r) :
    surfaceTemperature σSB (viscousHeating ν σ (keplerFrequency μ)) r ^ 4
      = 3 * μ * Mdot / (8 * π * σSB * r ^ 3) * (1 - √(r₀ / r)) := by
  have h0 := h.inner_nonneg
  have hr0 : 0 < r := h0.trans_lt hr
  have h1 : √(r₀ / r) ≤ 1 := sqrt_le_one.2 ((div_le_one hr0).2 hr.le)
  have hq : 0 ≤ viscousHeating ν σ (keplerFrequency μ) r := by
    rw [h.viscousHeating_eq hμ hr]
    exact mul_nonneg (by positivity) (sub_nonneg.2 h1)
  have e := two_mul_surfaceTemperature_pow (q := viscousHeating ν σ (keplerFrequency μ)) hσ hq
  rw [h.viscousHeating_eq hμ hr] at e
  have hπ := pi_ne_zero
  have := hr0.ne'
  generalize √(r₀ / r) = a at e ⊢
  field_simp at e ⊢
  linear_combination e

/-- **Far outside the temperature falls as `r^(-3/4)`.** -/
theorem IsSteadyDisc.tendsto_surfaceTemperature (h : IsSteadyDisc μ r₀ Mdot ν σ v) (hμ : 0 < μ)
    (hM : 0 ≤ Mdot) (hσ : 0 < σSB) :
    Tendsto (fun r => surfaceTemperature σSB (viscousHeating ν σ (keplerFrequency μ)) r
      * r ^ (3 / 4 : ℝ)) atTop (𝓝 ((3 * μ * Mdot / (8 * π * σSB)) ^ (4⁻¹ : ℝ))) := by
  have hl : Tendsto (fun r => (3 * μ * Mdot / (8 * π * σSB) * (1 - √(r₀ / r))) ^ (4⁻¹ : ℝ))
      atTop (𝓝 ((3 * μ * Mdot / (8 * π * σSB) * (1 - √0)) ^ (4⁻¹ : ℝ))) :=
    (((tendsto_const_nhds.div_atTop tendsto_id).sqrt.const_sub 1).const_mul _).rpow_const
      (Or.inr (by norm_num))
  rw [sqrt_zero, sub_zero, mul_one] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop r₀] with r hr
  have h0 := h.inner_nonneg
  have hr0 : 0 < r := h0.trans_lt hr
  have h1 : √(r₀ / r) ≤ 1 := sqrt_le_one.2 ((div_le_one hr0).2 hr.le)
  have hT : 0 ≤ surfaceTemperature σSB (viscousHeating ν σ (keplerFrequency μ)) r := by
    refine rpow_nonneg (div_nonneg ?_ (by positivity)) _
    rw [h.viscousHeating_eq hμ hr]
    exact mul_nonneg (by positivity) (sub_nonneg.2 h1)
  have e : 3 * μ * Mdot / (8 * π * σSB) * (1 - √(r₀ / r))
      = (surfaceTemperature σSB (viscousHeating ν σ (keplerFrequency μ)) r
        * r ^ (3 / 4 : ℝ)) ^ 4 := by
    have h3 : (r ^ (3 / 4 : ℝ)) ^ 4 = r ^ 3 := by
      rw [← rpow_mul_natCast hr0.le, ← rpow_natCast r 3]
      norm_num
    rw [mul_pow, h.surfaceTemperature_pow hμ hM hσ hr, h3]
    have := hr0.ne'
    have := pi_ne_zero
    field_simp
  rw [e]
  exact pow_rpow_inv_natCast (mul_nonneg hT (rpow_nonneg hr0.le _)) (by norm_num)

/-- **The spectrum of a disc with `T = T₁ r^(-3/4)`** at all radii:
`∫₀^∞ B_ω(T(r)) 2π r dr ∝ ω^(1/3)`. -/
theorem integral_planck_powerLawDisc (hħ : 0 < ħ) (hT₁ : 0 < T₁) (hω : 0 < ω) :
    ∫ r in Ioi 0, planckIntensity ħ c (T₁ * r ^ (-(3 / 4) : ℝ)) ω * (2 * π * r)
      = 2 * ħ / (3 * π ^ 2 * c ^ 2) * (T₁ / ħ) ^ (8 / 3 : ℝ)
        * (Gamma (8 / 3) * ∑' n : ℕ, 1 / (n : ℝ) ^ (8 / 3 : ℝ)) * ω ^ (1 / 3 : ℝ) := by
  set a := ħ * ω / T₁ with ha
  have ha0 : 0 < a := div_pos (mul_pos hħ hω) hT₁
  set g : ℝ → ℝ := fun y => y ^ (8 / 3 - 1 : ℝ) / (exp (a * y) - 1) with hg
  have hint : ∫ y in Ioi 0, g y
      = a ^ (-(8 / 3) : ℝ) * (Gamma (8 / 3) * ∑' n : ℕ, 1 / (n : ℝ) ^ (8 / 3 : ℝ)) := by
    have h := integral_comp_mul_left_Ioi
      (fun x => x ^ (8 / 3 - 1 : ℝ) / (exp x - 1)) 0 ha0
    rw [mul_zero, integral_rpow_div_exp_sub_one (by norm_num), smul_eq_mul] at h
    have e : EqOn g (fun y => a ^ (-(5 / 3) : ℝ)
        * ((a * y) ^ (8 / 3 - 1 : ℝ) / (exp (a * y) - 1))) (Ioi 0) := by
      intro y (hy : 0 < y)
      have h1 : a ^ (-(5 / 3) : ℝ) * a ^ (8 / 3 - 1 : ℝ) = 1 := by
        rw [← rpow_add ha0]
        norm_num
      simp only [hg]
      rw [mul_rpow ha0.le hy.le, mul_div_assoc', ← mul_assoc, h1, one_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, h, ← mul_assoc,
      ← rpow_neg_one a, ← rpow_add ha0]
    norm_num
  have e : EqOn (fun r => planckIntensity ħ c (T₁ * r ^ (-(3 / 4) : ℝ)) ω * (2 * π * r))
      (fun r => 2 * ħ * ω ^ 3 / (3 * π ^ 2 * c ^ 2)
        * ((3 / 4 * r ^ (3 / 4 - 1 : ℝ)) • g (r ^ (3 / 4 : ℝ)))) (Ioi 0) := by
    intro r (hr : 0 < r)
    have hp : 0 < r ^ (3 / 4 : ℝ) := rpow_pos_of_pos hr _
    have hβ : (T₁ * r ^ (-(3 / 4) : ℝ))⁻¹ * (ħ * ω) = a * r ^ (3 / 4 : ℝ) := by
      rw [rpow_neg hr.le, ha]
      field_simp
    have hr1 : r ^ (3 / 4 - 1 : ℝ) * (r ^ (3 / 4 : ℝ)) ^ (8 / 3 - 1 : ℝ) = r := by
      rw [← rpow_mul hr.le, ← rpow_add hr]
      norm_num
    have hm := modeEnergy_eq (q := ħ * ω) (β := (T₁ * r ^ (-(3 / 4) : ℝ))⁻¹)
      (mul_pos hħ hω) (inv_pos.2 (mul_pos hT₁ (rpow_pos_of_pos hr _)))
    rw [hβ] at hm
    have he : exp (a * r ^ (3 / 4 : ℝ)) - 1 ≠ 0 :=
      (sub_pos.2 (one_lt_exp_iff.2 (mul_pos ha0 hp))).ne'
    have hπ := pi_ne_zero
    simp only [planckIntensity, spectralEnergyDensity, photonModeDensity, hm, hg, smul_eq_mul]
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    generalize exp (a * r ^ (3 / 4 : ℝ)) - 1 = E at he ⊢
    have hr1' : r ^ (3 / 4 - 1 : ℝ) * ((r ^ (3 / 4 : ℝ)) ^ (8 / 3 - 1 : ℝ) / E) = r / E := by
      rw [mul_div_assoc', hr1]
    rw [mul_assoc (3 / 4 : ℝ), hr1']
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
    integral_comp_rpow_Ioi_of_pos (g := g) (by norm_num : (0 : ℝ) < 3 / 4), hint]
  have h1 : a ^ (-(8 / 3) : ℝ) = (T₁ / ħ) ^ (8 / 3 : ℝ) * ω ^ (-(8 / 3) : ℝ) := by
    rw [ha, rpow_neg ha0.le, rpow_neg hω.le, ← inv_rpow ha0.le,
      show (ħ * ω / T₁)⁻¹ = T₁ / ħ * ω⁻¹ by field_simp,
      mul_rpow (by positivity) (inv_nonneg.2 hω.le), inv_rpow hω.le]
  have h2 : ω ^ 3 * ω ^ (-(8 / 3) : ℝ) = ω ^ (1 / 3 : ℝ) := by
    rw [← rpow_natCast ω 3, ← rpow_add hω]
    norm_num
  rw [h1, ← h2]
  ring

/-! ### The efficiency -/

/-- **With Newton's gravity and the inner edge at `6 G M/c²` the efficiency is `1/12`.** -/
theorem IsSteadyDisc.newtonian_efficiency (h : IsSteadyDisc μ (6 * μ / c ^ 2) Mdot ν σ v)
    (hμ : 0 < μ) (hc : c ≠ 0) (hM : Mdot ≠ 0) :
    (∫ r in Ioi (6 * μ / c ^ 2), 2 * π * r * viscousHeating ν σ (keplerFrequency μ) r)
      / (Mdot * c ^ 2) = 1 / 12 := by
  rw [(h.luminosity hμ (div_pos (by positivity) (pow_two_pos_of_ne_zero hc))).2]
  have := hμ.ne'
  field_simp
  ring

/-- **A black hole without rotation**: a particle that spirals in to the last stable orbit `6M` has
given away the fraction `1 - √(8/9)` of its rest energy, less than the Newtonian `1/12`. -/
theorem schwarzschild_efficiency (hM : 0 < M) :
    1 - kerrCircularEnergy M 0 (6 * M) = 1 - √(8 / 9) ∧ 1 - √(8 / 9 : ℝ) < 1 / 12 := by
  refine ⟨by rw [kerrCircularEnergy_marginal_zero hM], ?_⟩
  have h : (11 / 12 : ℝ) < √(8 / 9) := (lt_sqrt (by norm_num)).2 (by norm_num)
  linarith

/-- **An extremal black hole**: along the orbits that rotate with it the binding energy tends to
`1 - 1/√3` of the rest energy at the last stable orbit. -/
theorem tendsto_extremal_efficiency (hM : 0 < M) :
    Tendsto (fun r => 1 - kerrCircularEnergy M M r) (𝓝[>] M) (𝓝 (1 - 1 / √3)) :=
  (tendsto_kerrCircularEnergy_extremal hM).const_sub 1

end PhysicsMath.Astrophysics.AccretionDiscs
