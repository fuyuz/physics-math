module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import PhysicsMath.Elasticity.Dislocations.Screw
public import PhysicsMath.Mathematics.DiscIntegrals

/-!
# Forces on screw dislocations

Two parallel screw dislocations at the distance `d` in a cylinder of radius `R` around one of them
have, besides their own energies, the interaction energy `(mu b₁ b₂/2π) log (R/d)` per length. It
is the energy that the Peach–Koehler force `b₂ σ_yz` comes from: like dislocations repel with
`mu b₁ b₂/(2πd)`. A free plane surface pulls a dislocation out, as an image dislocation of the
opposite sign behind it would do. And a dislocation with a large Burgers vector gains energy by
splitting.

## Physical assumptions
- Linear isotropic elasticity (`Linear/Postulates.lean`). The elastic energy is that of the sum of
  the two distortions.

## Main definitions
- `screwInteractionDensity mu b₁ b₂ w`, `screwInteraction mu b₁ b₂ w R`

## Main results
- `hookeEnergy_screwDistortion_add`: the energy of two is the sum and the interaction
- `screwInteraction_eq`: `(mu b₁ b₂/2π) log (R/‖w‖)`
- `hasDerivAt_screwInteraction`: the force is `b₂` times the stress of the first dislocation
- `screw_free_surface`, `screw_image_force`: the image solution and the force `mu b²/(4πd)`
- `screwEnergy_add_lt`: splitting a Burgers vector into two of the same sign lowers the energy

## Not covered
The core, dislocations that are not parallel, and the outer boundary of the cylinder.

## References
- M. Peach, J. S. Koehler, *The Forces Exerted on Dislocations and the Stress Fields Produced by
  Them*, Phys. Rev. **80**, 436 (1950)
-/

@[expose] public section

open Complex MeasureTheory Set Metric PhysicsMath.Mathematics PhysicsMath.Elasticity.Linear
open Real hiding log
open scoped ComplexConjugate Matrix

namespace PhysicsMath.Elasticity.Dislocations

variable {b b₁ b₂ lam mu d r₀ R : ℝ} {w z : ℂ}

/-- The **interaction energy** per length and area of a screw dislocation at the origin and one at
`w`: `mu` times the product of their displacement gradients. -/
noncomputable def screwInteractionDensity (mu b₁ b₂ : ℝ) (w z : ℂ) : ℝ :=
  mu * ((screwGradient b₁ z).re * (screwGradient b₂ (z - w)).re
    + (screwGradient b₁ z).im * (screwGradient b₂ (z - w)).im)

/-- The interaction energy per length in the disc of radius `R` around the first dislocation. -/
noncomputable def screwInteraction (mu b₁ b₂ : ℝ) (w : ℂ) (R : ℝ) : ℝ :=
  ∫ z in ball 0 R, screwInteractionDensity mu b₁ b₂ w z

/-- The elastic energy of the two dislocations is the sum of their energies and the interaction. -/
theorem hookeEnergy_screwDistortion_add (lam mu b₁ b₂ : ℝ) (w z : ℂ) :
    hookeEnergy lam mu (screwDistortion b₁ z + screwDistortion b₂ (z - w))
      = hookeEnergy lam mu (screwDistortion b₁ z) + hookeEnergy lam mu (screwDistortion b₂ (z - w))
        + screwInteractionDensity mu b₁ b₂ w z := by
  simp only [hookeEnergy_eq_components, screwInteractionDensity]
  simp [screwDistortion]
  ring

private theorem norm_screwGradient (b : ℝ) (z : ℂ) :
    ‖screwGradient b z‖ = |b / (2 * π)| * ‖z‖⁻¹ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [screwGradient]
  have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  rw [screwGradient, Complex.norm_mul, norm_div, Complex.norm_mul, norm_I, one_mul, norm_real,
    norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (normSq_nonneg z), normSq_eq_norm_sq]
  field_simp

private theorem measurable_screwInteractionDensity (mu b₁ b₂ : ℝ) (w : ℂ) :
    Measurable (screwInteractionDensity mu b₁ b₂ w) := by
  unfold screwInteractionDensity screwGradient
  fun_prop

/-- The interaction energy density is integrable, also at the two cores. -/
theorem integrableOn_screwInteractionDensity (hw : w ≠ 0) (mu b₁ b₂ R : ℝ) :
    IntegrableOn (screwInteractionDensity mu b₁ b₂ w) (ball 0 R) := by
  set C := |mu| * |b₁ / (2 * π)| * |b₂ / (2 * π)| * ‖w‖⁻¹ with hC
  have h0 := integrableOn_ball_inv_norm_sub 0 R
  have h1 := integrableOn_ball_inv_norm_sub w R
  simp only [sub_zero] at h0
  refine Integrable.mono' ((h0.add h1).const_mul C)
    (measurable_screwInteractionDensity mu b₁ b₂ w).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  have hbound : |screwInteractionDensity mu b₁ b₂ w z|
      ≤ |mu| * (‖screwGradient b₁ z‖ * ‖screwGradient b₂ (z - w)‖) := by
    rw [screwInteractionDensity, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    set u := screwGradient b₁ z
    set v := screwGradient b₂ (z - w)
    have h : u.re * v.re + u.im * v.im = (u * conj v).re := by
      simp [mul_re]
    rw [h]
    exact (abs_re_le_norm _).trans_eq (by rw [Complex.norm_mul, norm_conj])
  rw [Real.norm_eq_abs]
  refine hbound.trans ?_
  rw [norm_screwGradient, norm_screwGradient, Pi.add_apply]
  -- `1/(r s) ≤ (1/r + 1/s)/‖w‖` because `r + s ≥ ‖w‖`
  have key : ‖z‖⁻¹ * ‖z - w‖⁻¹ ≤ ‖w‖⁻¹ * (‖z‖⁻¹ + ‖z - w‖⁻¹) := by
    have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
    have htri : ‖w‖ ≤ ‖z‖ + ‖z - w‖ := by
      have := norm_sub_le z (z - w)
      rwa [sub_sub_cancel] at this
    rcases eq_or_ne z 0 with rfl | hz
    · simp only [norm_zero, inv_zero, zero_mul]
      positivity
    rcases eq_or_ne (z - w) 0 with hzw | hzw
    · simp only [hzw, norm_zero, inv_zero, mul_zero]
      positivity
    have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
    have hs : 0 < ‖z - w‖ := norm_pos_iff.2 hzw
    rw [inv_add_inv hr.ne' hs.ne', ← mul_inv, div_eq_mul_inv, ← mul_assoc]
    refine le_mul_of_one_le_left (by positivity) ?_
    rw [inv_mul_eq_div, one_le_div hw']
    exact htri
  have := mul_le_mul_of_nonneg_left key
    (by positivity : 0 ≤ |mu| * |b₁ / (2 * π)| * |b₂ / (2 * π)|)
  rw [hC]
  linear_combination this

private theorem screwInteractionDensity_eq (mu b₁ b₂ : ℝ) (w z : ℂ) (hzw : z ≠ w) :
    screwInteractionDensity mu b₁ b₂ w z
      = mu * b₁ * b₂ / (4 * π ^ 2) * (‖z‖ ^ 2)⁻¹ * (z / (z - w)).re := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [screwInteractionDensity, screwGradient]
  have h1 : normSq z ≠ 0 := (normSq_pos.2 hz).ne'
  have h2 : normSq (z - w) ≠ 0 := (normSq_pos.2 (sub_ne_zero.2 hzw)).ne'
  have h3 : (z / (z - w)).re = (z.re * (z - w).re + z.im * (z - w).im) / normSq (z - w) := by
    rw [div_re]
    ring
  rw [screwInteractionDensity, screwGradient_re, screwGradient_im, screwGradient_re,
    screwGradient_im, h3, ← normSq_eq_norm_sq]
  field_simp
  ring

/-- The integral over a circle around the first dislocation: it vanishes inside the radius of the
second one, and is `mu b₁ b₂/(2π r²)` outside. -/
private theorem integral_circle_density (mu b₁ b₂ : ℝ) {r : ℝ} (hr : 0 < r) (hrw : r ≠ ‖w‖) :
    ∫ θ in -π..π, screwInteractionDensity mu b₁ b₂ w (circleMap 0 r θ)
      = if ‖w‖ < r then mu * b₁ * b₂ / (2 * π) * (r ^ 2)⁻¹ else 0 := by
  have hne : ∀ θ, circleMap 0 r θ ≠ w := fun θ h => by
    apply hrw
    rw [← h, norm_circleMap_zero, abs_of_pos hr]
  have hcont : Continuous fun θ => circleMap 0 r θ / (circleMap 0 r θ - w) :=
    (continuous_circleMap 0 r).div₀ ((continuous_circleMap 0 r).sub continuous_const)
      fun θ => sub_ne_zero.2 (hne θ)
  -- the integral of `z/(z - w)` over the angle is a circle integral
  have hcirc : ∫ θ in -π..π, circleMap 0 r θ / (circleMap 0 r θ - w)
      = -I * ∮ z in C(0, r), (z - w)⁻¹ := by
    have hper : Function.Periodic (fun θ => circleMap 0 r θ / (circleMap 0 r θ - w)) (2 * π) :=
      fun θ => by simp only [periodic_circleMap 0 r θ]
    have h := hper.intervalIntegral_add_eq (-π) 0
    rw [show -π + 2 * π = π by ring, zero_add] at h
    rw [h, circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [deriv_circleMap, smul_eq_mul]
    linear_combination (circleMap 0 r θ / (circleMap 0 r θ - w)) * I_mul_I
  have hval : (∮ z in C(0, r), (z - w)⁻¹) = if ‖w‖ < r then 2 * π * I else 0 := by
    split_ifs with h
    · exact circleIntegral.integral_sub_inv_of_mem_ball (by rwa [mem_ball_zero_iff])
    · have h' : r < ‖w‖ := lt_of_le_of_ne (not_lt.1 h) hrw
      refine DiffContOnCl.circleIntegral_eq_zero hr.le ?_
      refine DifferentiableOn.diffContOnCl fun z hz => ?_
      rw [closure_ball _ hr.ne', mem_closedBall_zero_iff] at hz
      have : z - w ≠ 0 := sub_ne_zero.2 fun e => by
        rw [e] at hz
        exact absurd h' (not_lt.2 hz)
      exact ((differentiableAt_id.sub_const w).inv this).differentiableWithinAt
  have hre : ∫ θ in -π..π, (circleMap 0 r θ / (circleMap 0 r θ - w)).re
      = if ‖w‖ < r then 2 * π else 0 := by
    have h := reCLM.intervalIntegral_comp_comm (μ := volume) (hcont.intervalIntegrable (-π) π)
    simp only [reCLM_apply] at h
    rw [h, hcirc, hval]
    split_ifs <;> simp
  have heq : ∀ θ, screwInteractionDensity mu b₁ b₂ w (circleMap 0 r θ)
      = mu * b₁ * b₂ / (4 * π ^ 2) * (r ^ 2)⁻¹
        * (circleMap 0 r θ / (circleMap 0 r θ - w)).re := fun θ => by
    rw [screwInteractionDensity_eq _ _ _ _ _ (hne θ), norm_circleMap_zero, sq_abs]
  simp only [heq]
  rw [intervalIntegral.integral_const_mul, hre]
  split_ifs
  · field_simp
    ring
  · rw [mul_zero]

/-- **The interaction energy of two parallel screw dislocations** in the disc of radius `R`, the
second one inside at `w`: `(mu b₁ b₂/2π) log (R/‖w‖)`. -/
theorem screwInteraction_eq (hw : w ≠ 0) (hwR : ‖w‖ < R) (mu b₁ b₂ : ℝ) :
    screwInteraction mu b₁ b₂ w R = mu * b₁ * b₂ / (2 * π) * Real.log (R / ‖w‖) := by
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  rw [screwInteraction, integral_ball_eq_integral_circleMap
    (measurable_screwInteractionDensity mu b₁ b₂ w)
    (integrableOn_screwInteractionDensity hw mu b₁ b₂ R)]
  have h : ∫ r in Ioo 0 R, r * ∫ θ in -π..π, screwInteractionDensity mu b₁ b₂ w (circleMap 0 r θ)
      = ∫ r in Ioo 0 R, (Ioi ‖w‖).indicator (fun r => mu * b₁ * b₂ / (2 * π) * r⁻¹) r := by
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    have hae : ∀ᵐ r : ℝ, r ≠ ‖w‖ := by
      simp [ae_iff, measure_singleton]
    filter_upwards [hae] with r hr hrR
    rw [integral_circle_density mu b₁ b₂ hrR.1 hr]
    by_cases h : ‖w‖ < r
    · rw [ite_eq_left h, indicator_of_mem (show r ∈ Ioi ‖w‖ from h)]
      have := hrR.1.ne'
      field_simp
    · rw [ite_eq_right h, indicator_of_notMem (show r ∉ Ioi ‖w‖ from h), mul_zero]
  have hset : Ioo 0 R ∩ Ioi ‖w‖ = Ioo ‖w‖ R := by
    rw [Ioo_inter_Ioi, max_eq_right hw'.le]
  rw [h, setIntegral_indicator measurableSet_Ioi, hset, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hwR.le,
    integral_inv_of_pos hw' (hw'.trans hwR)]

/-- **The Peach–Koehler force**: moving the second dislocation away along the `x` axis, the
interaction energy falls at the rate `b₂ σ_yz`, with the stress `σ_yz = mu b₁/(2πd)` of the first
one there. Like dislocations repel. -/
theorem hasDerivAt_screwInteraction (hd : 0 < d) (hdR : d < R) (mu b₁ b₂ : ℝ) :
    HasDerivAt (fun d : ℝ => screwInteraction mu b₁ b₂ d R)
      (-(b₂ * (mu * (screwGradient b₁ d).im))) d := by
  have h : HasDerivAt (fun d => mu * b₁ * b₂ / (2 * π) * (Real.log R - Real.log d))
      (mu * b₁ * b₂ / (2 * π) * -d⁻¹) d :=
    ((Real.hasDerivAt_log hd.ne').const_sub _).const_mul _
  have he : (fun d : ℝ => screwInteraction mu b₁ b₂ d R)
      =ᶠ[nhds d] fun d => mu * b₁ * b₂ / (2 * π) * (Real.log R - Real.log d) := by
    filter_upwards [Ioo_mem_nhds hd hdR] with y hy
    have hn : ‖(y : ℂ)‖ = y := by rw [norm_real, Real.norm_of_nonneg hy.1.le]
    rw [screwInteraction_eq (ofReal_ne_zero.2 hy.1.ne') (by rw [hn]; exact hy.2), hn,
      Real.log_div (hd.trans hdR).ne' hy.1.ne']
  refine (h.congr_of_eventuallyEq he).congr_deriv ?_
  have hd' := hd.ne'
  rw [screwGradient_im, ofReal_re, normSq_ofReal]
  field_simp

/-- **A free surface and the image dislocation**: with a second dislocation `-b` at `-d`, the plane
`x = 0` carries no stress `σ_xz = mu ∂_x w`. -/
theorem screw_free_surface (b d : ℝ) (hz : z.re = 0) :
    (screwGradient b (z - d) + screwGradient (-b) (z + d)).re = 0 := by
  have h : normSq (z + d) = normSq (z - d) := by
    simp [normSq_apply, hz]
  rw [add_re, screwGradient_re, screwGradient_re, h]
  simp
  ring

/-- **The image force**: the stress of the image at the dislocation pulls it towards the free
surface with `mu b²/(4πd)` per length. -/
theorem screw_image_force (hd : d ≠ 0) (mu b : ℝ) :
    b * (mu * (screwGradient (-b) (d + d)).im) = -(mu * b ^ 2 / (4 * π * d)) := by
  rw [screwGradient_im, normSq_apply]
  simp
  field_simp
  ring

/-- **Large Burgers vectors split**: one dislocation `b₁ + b₂` has more energy than two separate
ones `b₁` and `b₂` of the same sign. -/
theorem screwEnergy_add_lt (hmu : 0 < mu) (hb : 0 < b₁ * b₂) (h0 : 0 < r₀) (h : r₀ < R) :
    screwEnergy lam mu b₁ r₀ R + screwEnergy lam mu b₂ r₀ R
      < screwEnergy lam mu (b₁ + b₂) r₀ R := by
  simp only [screwEnergy_eq h0 h.le]
  have hlog : 0 < Real.log (R / r₀) := Real.log_pos ((one_lt_div h0).2 h)
  have hpos : 0 < mu * (b₁ * b₂) / (2 * π) * Real.log (R / r₀) :=
    mul_pos (div_pos (mul_pos hmu hb) (by positivity)) hlog
  linear_combination hpos

end PhysicsMath.Elasticity.Dislocations
