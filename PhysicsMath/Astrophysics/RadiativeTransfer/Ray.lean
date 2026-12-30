module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.StatisticalMechanics.IdealGases.BlackBody

/-!
# Radiation along one ray, and Kirchhoff's laws of the spectrum

Light that runs along a ray through matter loses the fraction `κ ds` of its intensity on the way
`ds` and gains `κ S ds`: `dI/ds = -κ I + κ S`. Here `κ(s)` is the absorption coefficient and `S(s)`
the source function. With the optical depth `t(s) = ∫₀^s κ` the only solution is
`I = I₀ e^{-t} + ∫₀^s κ S e^{-(t(s) - t(u))} du`.

Behind a layer with constant source function `S` and optical depth `t` the intensity is
`S + (I₀ - S) e^{-t}`. A spectral line is a frequency at which the layer is more opaque
(`t_ℓ > t_c`). The line is brighter than its surroundings iff `S > I₀` and darker iff `S < I₀`: a
cold layer in front of a hot source shows dark lines, a hot layer bright ones. Whatever is opaque
shines with the intensity `S`, which is that of a black body if `S` is Planck's function
(Kirchhoff).

## Physical assumptions
- The **equation of transfer** along a ray, `dI/ds = -κ I + κ S` (`IsRaySolution`), is an input that
  describes the system. So is the statement that the source function of matter in local
  equilibrium is Planck's function.
- Planck's spectrum of the library (`IdealGases/BlackBody.lean`); the intensity of isotropic
  radiation of energy density `u` is `c u/(4π)`.

## Main definitions
- `opticalDepth`, `rayIntensity`, `IsRaySolution`, `layerIntensity`, `planckIntensity`

## Main results
- `isRaySolution_rayIntensity`, `IsRaySolution.eq_rayIntensity`
- `IsRaySolution.eq_layerIntensity`, `IsRaySolution.tendsto_of_opaque`
- `layerIntensity_lt_iff`, `lt_layerIntensity_iff`: bright and dark lines
- `strictMonoOn_planckIntensity`, `planckIntensity_lt_iff`: the source is brighter than the
  background iff it is hotter

## Not covered
Scattering (the source function is given here), the dependence of `κ` on the frequency beyond
"line" and "continuum", and the shape of lines.

## References
- A. Schuster, *Radiation Through a Foggy Atmosphere*, Astrophys. J. 21, 1 (1905)
-/

@[expose] public section

open Real MeasureTheory Set Filter PhysicsMath.StatisticalMechanics.IdealGases
open scoped Topology

namespace PhysicsMath.Astrophysics.RadiativeTransfer

/-- The **optical depth** `t(s) = ∫₀^s κ` of the path from `0` to `s`. -/
noncomputable def opticalDepth (κ : ℝ → ℝ) (s : ℝ) : ℝ := ∫ u in (0 : ℝ)..s, κ u

/-- The **equation of transfer** along a ray, `dI/ds = -κ I + κ S`. -/
def IsRaySolution (κ S I : ℝ → ℝ) : Prop :=
  ∀ s, HasDerivAt I (-(κ s * I s) + κ s * S s) s

/-- The intensity along a ray that starts with `I₀`:
`I₀ e^{-t(s)} + ∫₀^s κ S e^{-(t(s) - t(u))} du`. -/
noncomputable def rayIntensity (κ S : ℝ → ℝ) (I₀ s : ℝ) : ℝ :=
  I₀ * exp (-opticalDepth κ s)
    + ∫ u in (0 : ℝ)..s, κ u * S u * exp (-(opticalDepth κ s - opticalDepth κ u))

variable {κ S I : ℝ → ℝ} {I₀ : ℝ}

@[simp]
theorem opticalDepth_zero : opticalDepth κ 0 = 0 := intervalIntegral.integral_same

theorem hasDerivAt_opticalDepth (hκ : Continuous κ) (s : ℝ) :
    HasDerivAt (opticalDepth κ) (κ s) s :=
  intervalIntegral.integral_hasDerivAt_right (hκ.intervalIntegrable _ _)
    (hκ.stronglyMeasurableAtFilter _ _) hκ.continuousAt

@[simp]
theorem rayIntensity_zero : rayIntensity κ S I₀ 0 = I₀ := by
  simp [rayIntensity]

theorem isRaySolution_rayIntensity (hκ : Continuous κ) (hS : Continuous S) (I₀ : ℝ) :
    IsRaySolution κ S (rayIntensity κ S I₀) := by
  intro s
  have ht : Continuous (opticalDepth κ) :=
    continuous_iff_continuousAt.2 fun s => (hasDerivAt_opticalDepth hκ s).continuousAt
  have hg : Continuous fun u => κ u * S u * exp (opticalDepth κ u) :=
    (hκ.mul hS).mul (continuous_exp.comp ht)
  have e : rayIntensity κ S I₀ = fun s =>
      exp (-opticalDepth κ s) * (I₀ + ∫ u in (0 : ℝ)..s, κ u * S u * exp (opticalDepth κ u)) := by
    funext s
    rw [rayIntensity, mul_add, mul_comm I₀, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [neg_sub, sub_eq_neg_add (opticalDepth κ u), exp_add]
    ring
  have h := ((hasDerivAt_opticalDepth hκ s).neg.exp).mul
    ((intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 s)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).const_add I₀)
  rw [e]
  refine h.congr_deriv ?_
  have h1 : exp (-opticalDepth κ s) * exp (opticalDepth κ s) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  simp only [Pi.neg_apply]
  linear_combination κ s * S s * h1

/-- **The only solution** of the equation of transfer along a ray with the initial intensity
`I(0)`. -/
theorem IsRaySolution.eq_rayIntensity (h : IsRaySolution κ S I) (hκ : Continuous κ)
    (hS : Continuous S) : I = rayIntensity κ S (I 0) := by
  funext s
  have hd : ∀ u, HasDerivAt (fun u => (I u - rayIntensity κ S (I 0) u) * exp (opticalDepth κ u))
      0 u := fun u => by
    refine (((h u).sub (isRaySolution_rayIntensity hκ hS (I 0) u)).mul
      (hasDerivAt_opticalDepth hκ u).exp).congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  have hc := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
    (fun u => (hd u).deriv) s 0
  simp only [rayIntensity_zero, sub_self, zero_mul, mul_eq_zero, exp_ne_zero, or_false] at hc
  exact sub_eq_zero.1 hc

/-! ### A constant source function -/

/-- The intensity behind a layer with the constant source function `S` and the optical depth `t`,
for the incident intensity `I₀`. -/
noncomputable def layerIntensity (I₀ S t : ℝ) : ℝ := S + (I₀ - S) * exp (-t)

/-- For a constant source function, `I = S + (I₀ - S) e^{-t}`. -/
theorem IsRaySolution.eq_layerIntensity {S₀ : ℝ} (h : IsRaySolution κ (fun _ => S₀) I)
    (hκ : Continuous κ) (s : ℝ) : I s = layerIntensity (I 0) S₀ (opticalDepth κ s) := by
  have h' : IsRaySolution κ (fun _ => S₀)
      (fun s => layerIntensity (I 0) S₀ (opticalDepth κ s)) := by
    intro u
    refine (((hasDerivAt_opticalDepth hκ u).neg.exp.const_mul (I 0 - S₀)).const_add S₀).congr_deriv
      ?_
    simp only [layerIntensity, Pi.neg_apply]
    ring
  have e : layerIntensity (I 0) S₀ (opticalDepth κ 0) = I 0 := by
    simp [layerIntensity]
  rw [congrFun (h.eq_rayIntensity hκ continuous_const) s,
    congrFun (h'.eq_rayIntensity hκ continuous_const) s, e]

/-- **Whatever is opaque shines with its source function**: if the optical depth tends to
infinity, the intensity tends to `S`, whatever came in. -/
theorem IsRaySolution.tendsto_of_opaque {S₀ : ℝ} (h : IsRaySolution κ (fun _ => S₀) I)
    (hκ : Continuous κ) (ht : Tendsto (opticalDepth κ) atTop atTop) :
    Tendsto I atTop (𝓝 S₀) := by
  have h1 := ((tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul (I 0 - S₀)).const_add S₀
  rw [mul_zero, add_zero] at h1
  exact h1.congr fun s => (h.eq_layerIntensity hκ s).symm

/-! ### Kirchhoff's laws of the spectrum -/

variable {S₀ tc tl : ℝ}

/-- **Bright lines**: a layer that is more opaque in the line (`t_c < t_ℓ`) makes the line brighter
than its surroundings iff the source function exceeds the background. -/
theorem layerIntensity_lt_iff (h : tc < tl) :
    layerIntensity I₀ S₀ tc < layerIntensity I₀ S₀ tl ↔ I₀ < S₀ := by
  have he : 0 < exp (-tc) - exp (-tl) := sub_pos.2 (exp_lt_exp.2 (neg_lt_neg h))
  rw [layerIntensity, layerIntensity, ← sub_pos, show S₀ + (I₀ - S₀) * exp (-tl)
      - (S₀ + (I₀ - S₀) * exp (-tc)) = (S₀ - I₀) * (exp (-tc) - exp (-tl)) by ring,
    mul_pos_iff_of_pos_right he, sub_pos]

/-- **Dark lines**: the line is darker than its surroundings iff the source function is below the
background. -/
theorem lt_layerIntensity_iff (h : tc < tl) :
    layerIntensity I₀ S₀ tl < layerIntensity I₀ S₀ tc ↔ S₀ < I₀ := by
  have he : 0 < exp (-tc) - exp (-tl) := sub_pos.2 (exp_lt_exp.2 (neg_lt_neg h))
  rw [layerIntensity, layerIntensity, ← sub_pos, show S₀ + (I₀ - S₀) * exp (-tc)
      - (S₀ + (I₀ - S₀) * exp (-tl)) = (I₀ - S₀) * (exp (-tc) - exp (-tl)) by ring,
    mul_pos_iff_of_pos_right he, sub_pos]

/-! ### Planck's function -/

/-- **Planck's function** `B_ω(T) = c u_ω/(4π)`: the intensity of black-body radiation per angular
frequency, with `u_ω` Planck's spectrum of the energy density. -/
noncomputable def planckIntensity (ħ c T ω : ℝ) : ℝ :=
  c / (4 * π) * spectralEnergyDensity ħ c T⁻¹ ω

variable {ħ c ω T T₀ : ℝ}

/-- At every frequency a hotter black body is brighter. -/
theorem strictMonoOn_planckIntensity (hħ : 0 < ħ) (hc : 0 < c) (hω : 0 < ω) :
    StrictMonoOn (fun T => planckIntensity ħ c T ω) (Ioi 0) := by
  intro a (ha : 0 < a) b (hb : 0 < b) hab
  have hq : 0 < ħ * ω := mul_pos hħ hω
  have hm : modeEnergy (ħ * ω) a⁻¹ < modeEnergy (ħ * ω) b⁻¹ := by
    rw [modeEnergy_eq hq (inv_pos.2 ha), modeEnergy_eq hq (inv_pos.2 hb)]
    refine div_lt_div_of_pos_left hq (sub_pos.2 (one_lt_exp_iff.2 (mul_pos (inv_pos.2 hb) hq))) ?_
    exact sub_lt_sub_right (exp_lt_exp.2 (mul_lt_mul_of_pos_right (inv_strictAnti₀ ha hab) hq)) _
  have hd : 0 < photonModeDensity c ω := by
    unfold photonModeDensity
    positivity
  have hcπ : 0 < c / (4 * π) := by positivity
  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hm hd) hcπ

/-- A source in local equilibrium at `T` is brighter than a black body behind it at `T₀` iff it is
hotter. -/
theorem planckIntensity_lt_iff (hħ : 0 < ħ) (hc : 0 < c) (hω : 0 < ω) (hT : 0 < T)
    (hT₀ : 0 < T₀) : planckIntensity ħ c T₀ ω < planckIntensity ħ c T ω ↔ T₀ < T :=
  (strictMonoOn_planckIntensity hħ hc hω).lt_iff_lt hT₀ hT

end PhysicsMath.Astrophysics.RadiativeTransfer
