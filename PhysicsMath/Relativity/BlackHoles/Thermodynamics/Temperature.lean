module

public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Relativity.BlackHoles.Thermodynamics.Horizon

/-!
# The temperature of a black hole from the regularity of the horizon

In imaginary time the metric near a horizon is `f dτ² + dr²/f + …` with `f(r_+) = 0` and
`f'(r_+) = 2k`. If `τ` has the period `β`, the circle at the radius `r` has the circumference
`β √f(r)`, and its proper distance from the horizon is `∫_{r_+}^r dr/√f`. Their ratio tends to
`β k`. A smooth surface has the ratio `2π` at a point; so there is no conical tip at the horizon
exactly if `β = 2π/k`.

With the input of Gibbons and Hawking, that `ħ c / T` is this period, the temperature is
`T = ħ c k/(2π)`, in units with `k_B = 1`. For Schwarzschild `T = ħ c³/(8π G M)`.

## Physical assumptions
- The temperature of a black hole is `ħ c` divided by the period of imaginary time for which the
  Euclidean metric is regular (Gibbons–Hawking). This is an input: no quantum field theory on the
  black hole is described here. `HawkingRadiation.lean` obtains the same temperature from the
  radiation of a collapse, with other inputs.

## Main definitions
- `conicalRatio`
- `hawkingTemperature`

## Main results
- `tendsto_conicalRatio`: the ratio tends to `β k`
- `tendsto_conicalRatio_two_pi_iff`: regularity holds exactly for `β = 2π/k`
- `tendsto_conicalRatio_reissnerNordstrom`
- `hawkingTemperature_eq_of_regular`
- `hawkingTemperature_schwarzschild`

## References
- S. W. Hawking, *Particle creation by black holes*, Commun. Math. Phys. 43, 199 (1975)
- G. W. Gibbons, S. W. Hawking, *Action integrals and partition functions in quantum gravity*,
  Phys. Rev. D 15, 2752 (1977)
-/

@[expose] public section

open scoped Topology Interval
open Filter Set MeasureTheory

namespace PhysicsMath.Relativity.BlackHoles

/-- The circumference `β √f(r)` of the circle of imaginary time at the radius `r`, divided by its
proper distance `∫_{r_+}^r dr/√f` from the horizon. It is `0`, with no meaning, if `1/√f` is not
integrable there. -/
noncomputable def conicalRatio (f : ℝ → ℝ) (rp β r : ℝ) : ℝ :=
  β * √(f r) / ∫ s in rp..r, (√(f s))⁻¹

/-- The **Hawking temperature** `T = ħ c k/(2π)` of a horizon with the surface gravity `k`
(in units of `1/length`), with `k_B = 1`. -/
noncomputable def hawkingTemperature (ħ c k : ℝ) : ℝ := ħ * c * k / (2 * Real.pi)

variable {f : ℝ → ℝ} {rp β k : ℝ}

/-- Near a simple zero the proper distance to the horizon is finite. -/
private theorem intervalIntegrable_inv_sqrt {r : ℝ} (hr : rp < r) (hk : 0 < k)
    (hc : ContinuousOn f (Ioc rp r)) (hle : ∀ s ∈ Ioc rp r, k * (s - rp) ≤ f s) :
    IntervalIntegrable (fun s => (√(f s))⁻¹) volume rp r := by
  have hg : IntervalIntegrable (fun s => (√k)⁻¹ * (s - rp) ^ (-(1 / 2) : ℝ)) volume rp r := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r - rp)
      (show (-1 : ℝ) < -(1 / 2) by norm_num)).comp_sub_right rp
    rw [zero_add, sub_add_cancel] at h
    exact h.const_mul _
  refine hg.mono_fun' ?_ ?_
  · rw [uIoc_of_le hr.le]
    refine ContinuousOn.aestronglyMeasurable (fun s hs => ?_) measurableSet_Ioc
    have hpos : 0 < f s := (mul_pos hk (sub_pos.2 hs.1)).trans_le (hle s hs)
    exact (hc s hs).sqrt.inv₀ (Real.sqrt_pos.2 hpos).ne'
  · rw [uIoc_of_le hr.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have h0 : 0 < s - rp := sub_pos.2 hs.1
    have e : (s - rp) ^ (-(1 / 2) : ℝ) = (√(s - rp))⁻¹ := by
      rw [Real.rpow_neg h0.le, ← Real.sqrt_eq_rpow]
    rw [Real.norm_of_nonneg (by positivity), e, ← mul_inv, ← Real.sqrt_mul hk.le]
    exact inv_anti₀ (Real.sqrt_pos.2 (mul_pos hk h0)) (Real.sqrt_le_sqrt (hle s hs))

/-- Near the horizon the proper distance to it is finite. -/
theorem eventually_intervalIntegrable_inv_sqrt (hf : ContDiffAt ℝ 1 f rp) (h0 : f rp = 0)
    (hd : HasDerivAt f (2 * k) rp) (hk : 0 < k) :
    ∀ᶠ r in 𝓝[>] rp, IntervalIntegrable (fun s => (√(f s))⁻¹) volume rp r := by
  have hslope : ∀ᶠ s in 𝓝[>] rp, k * (s - rp) ≤ f s := by
    have h := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsGT_le_nhdsNE rp)
    filter_upwards [h.eventually_const_lt (show k < 2 * k by linarith), self_mem_nhdsWithin]
      with s hs (hs' : rp < s)
    rw [slope_def_field, h0, sub_zero, lt_div_iff₀ (sub_pos.2 hs')] at hs
    exact hs.le
  have hcont : ∀ᶠ s in 𝓝[>] rp, ContinuousAt f s :=
    ((hf.eventually (by simp)).mono fun s hs => hs.continuousAt).filter_mono nhdsWithin_le_nhds
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (hslope.and hcont)
  filter_upwards [Ioc_mem_nhdsGT hu] with r hr
  have hsub' : Ioc rp r ⊆ Ioc rp u := Ioc_subset_Ioc_right hr.2
  exact intervalIntegrable_inv_sqrt hr.1 hk
    (fun s hs => (hsub (hsub' hs)).2.continuousWithinAt) fun s hs => (hsub (hsub' hs)).1

/-- **The opening angle at the horizon**: `β √f(r)` divided by the proper distance to the horizon
tends to `β k`, where `f'(r_+) = 2k`. -/
theorem tendsto_conicalRatio (hf : ContDiffAt ℝ 1 f rp) (h0 : f rp = 0)
    (hd : HasDerivAt f (2 * k) rp) (hk : 0 < k) (β : ℝ) :
    Tendsto (conicalRatio f rp β) (𝓝[>] rp) (𝓝 (β * k)) := by
  have hpos : ∀ᶠ s in 𝓝[>] rp, 0 < f s := by
    have h := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsGT_le_nhdsNE rp)
    filter_upwards [h.eventually_const_lt (show (0 : ℝ) < 2 * k by linarith),
      self_mem_nhdsWithin] with s hs (hs' : rp < s)
    rwa [slope_def_field, h0, sub_zero, div_pos_iff_of_pos_right (sub_pos.2 hs')] at hs
  have hnhds : ∀ᶠ s in 𝓝[>] rp, ContDiffAt ℝ 1 f s :=
    (hf.eventually (by simp)).filter_mono nhdsWithin_le_nhds
  have hint := eventually_intervalIntegrable_inv_sqrt hf h0 hd hk
  have hcont : ∀ᶠ s in 𝓝[>] rp, ContinuousAt (fun s => (√(f s))⁻¹) s := by
    filter_upwards [hpos, hnhds] with s hs hs'
    exact hs'.continuousAt.sqrt.inv₀ (Real.sqrt_pos.2 hs).ne'
  -- the derivatives of the numerator and of the denominator
  have hnum : ∀ᶠ s in 𝓝[>] rp,
      HasDerivAt (fun s => β * √(f s)) (β * (deriv f s / (2 * √(f s)))) s := by
    filter_upwards [hpos, hnhds] with s hs hs'
    exact ((hs'.differentiableAt one_ne_zero).hasDerivAt.sqrt hs.ne').const_mul β
  have hden : ∀ᶠ s in 𝓝[>] rp,
      HasDerivAt (fun r => ∫ s in rp..r, (√(f s))⁻¹) (√(f s))⁻¹ s := by
    have hcont' := eventually_eventually_nhdsWithin.2 hcont
    filter_upwards [hint, hcont, hcont', self_mem_nhdsWithin] with r hr hc hc' (hr' : rp < r)
    have hev : ∀ᶠ s in 𝓝 r, ContinuousAt (fun s => (√(f s))⁻¹) s := by
      rw [nhdsWithin_eq_nhds.2 (Ioi_mem_nhds hr')] at hc'
      exact hc'
    obtain ⟨t, ht, hto, hrt⟩ := _root_.mem_nhds_iff.1 hev
    exact intervalIntegral.integral_hasDerivAt_right hr
      (ContinuousOn.stronglyMeasurableAtFilter hto
        (fun s hs => (ht hs).continuousWithinAt) r hrt) hc
  refine HasDerivAt.lhopital_zero_nhdsGT hnum hden ?_ ?_ ?_ ?_
  · filter_upwards [hpos] with s hs
    exact inv_ne_zero (Real.sqrt_pos.2 hs).ne'
  · have h := ((hf.continuousAt.sqrt).const_mul β).tendsto
    rw [h0, Real.sqrt_zero, mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · obtain ⟨u, hu : rp < u, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hint
    have hi : IntervalIntegrable (fun s => (√(f s))⁻¹) volume rp u := hsub ⟨hu, le_rfl⟩
    have h := intervalIntegral.continuousOn_primitive_interval (a := rp) (b := u)
      ((intervalIntegrable_iff' (by simp)).1 hi) rp left_mem_uIcc
    rw [ContinuousWithinAt, intervalIntegral.integral_same] at h
    refine h.mono_left (nhdsWithin_le_iff.2 ?_)
    rw [uIcc_of_le hu.le]
    exact Icc_mem_nhdsGT hu
  · have h := (((hf.fderiv_right (m := 0) le_rfl).continuousAt.clm_apply
      (continuousAt_const (y := (1 : ℝ)))).const_mul (β / 2)).tendsto
    rw [show fderiv ℝ f rp 1 = 2 * k from hd.deriv, show β / 2 * (2 * k) = β * k by ring] at h
    refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [hpos] with s hs
    have := (Real.sqrt_pos.2 hs).ne'
    rw [fderiv_apply_one_eq_deriv]
    field_simp

/-- **Regularity at the horizon fixes the period**: there is no conical tip, that is, the ratio
tends to `2π`, exactly if `β = 2π/k`. -/
theorem tendsto_conicalRatio_two_pi_iff (hf : ContDiffAt ℝ 1 f rp) (h0 : f rp = 0)
    (hd : HasDerivAt f (2 * k) rp) (hk : 0 < k) (β : ℝ) :
    Tendsto (conicalRatio f rp β) (𝓝[>] rp) (𝓝 (2 * Real.pi)) ↔ β = 2 * Real.pi / k := by
  have h := tendsto_conicalRatio hf h0 hd hk β
  rw [eq_div_iff hk.ne']
  exact ⟨tendsto_nhds_unique h, fun e => e ▸ h⟩

/-- The charged black hole that is not extremal is regular exactly for the period `2π/k` with its
surface gravity `k = (r_+ - r_-)/(2 r_+²)`. -/
theorem tendsto_conicalRatio_reissnerNordstrom {rm rq : ℝ} (hq : rq ^ 2 = rp * rm)
    (hrp : 0 < rp) (hlt : rm < rp) (β : ℝ) :
    Tendsto (conicalRatio (reissnerNordstromFunction (rp + rm) rq 0) rp β) (𝓝[>] rp)
        (𝓝 (2 * Real.pi))
      ↔ β = 2 * Real.pi / surfaceGravity rp rm := by
  refine tendsto_conicalRatio_two_pi_iff ?_ ?_
    (hasDerivAt_reissnerNordstromFunction_horizon hq hrp.ne')
    (div_pos (sub_pos.2 hlt) (by positivity)) β
  · exact ((contDiffOn_reissnerNordstromFunction _ _ _).contDiffAt
      (isOpen_Ioi.mem_nhds hrp)).of_le (WithTop.coe_le_coe.2 le_top)
  · rw [reissnerNordstromFunction_factorized hq hrp.ne', sub_self, zero_mul, zero_div]

/-- **The temperature from regularity**: if `β` is a period for which the horizon is regular, then
`ħ c / β` is the Hawking temperature `ħ c k/(2π)`. -/
theorem hawkingTemperature_eq_of_regular (hf : ContDiffAt ℝ 1 f rp) (h0 : f rp = 0)
    (hd : HasDerivAt f (2 * k) rp) (hk : 0 < k) (ħ c : ℝ)
    (h : Tendsto (conicalRatio f rp β) (𝓝[>] rp) (𝓝 (2 * Real.pi))) :
    ħ * c / β = hawkingTemperature ħ c k := by
  rw [(tendsto_conicalRatio_two_pi_iff hf h0 hd hk β).1 h, hawkingTemperature]
  field_simp

/-- **The temperature of the Schwarzschild black hole**, `T = ħ c/(4π r_s)`. -/
theorem hawkingTemperature_schwarzschild (ħ c rs : ℝ) :
    hawkingTemperature ħ c (surfaceGravity rs 0) = ħ * c / (4 * Real.pi * rs) := by
  rcases eq_or_ne rs 0 with h | h
  · simp [h, hawkingTemperature, surfaceGravity]
  · rw [hawkingTemperature, surfaceGravity]
    field_simp
    ring

/-- With `r_s = 2 G M / c²`: `T = ħ c³/(8π G M)`. -/
theorem hawkingTemperature_mass (ħ c G M : ℝ) :
    hawkingTemperature ħ c (surfaceGravity (2 * G * M / c ^ 2) 0)
      = ħ * c ^ 3 / (8 * Real.pi * G * M) := by
  rw [hawkingTemperature_schwarzschild]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  field_simp
  ring

end PhysicsMath.Relativity.BlackHoles
