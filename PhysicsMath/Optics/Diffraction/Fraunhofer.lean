module

public import PhysicsMath.Optics.Diffraction.PointSources
public import PhysicsMath.Optics.Diffraction.RayleighSommerfeld

/-!
# Fraunhofer's limit

Far away in the direction `s`, with `s_z > 0`, the field behind a screen is the spherical wave
`e^{ikR}/R` times `-(ik s_z/2π) ∫ U₀(y) e^{-ik s·y} dy`: the pattern far away is the Fourier
transform of the field in the opening.

## Physical assumptions
Those of `RayleighSommerfeld.lean`; the field in the plane of the screen vanishes outside a
bounded set.

## Main results
- `tendsto_farField_diffractionKernel`: the kernel far away
- `tendsto_farField_screenField`: **Fraunhofer's limit**

## References
- M. Born, E. Wolf, *Principles of Optics*
-/

@[expose] public section

open Complex PhysicsMath.Mathematics MeasureTheory Filter Set
open scoped Topology Real Matrix

namespace PhysicsMath.Optics.Diffraction

/-- The Fourier integral `∫ U₀(y) e^{-ik s·y} dy` of the field in the plane of the screen. -/
noncomputable def apertureFourier (k : ℝ) (U₀ : (Fin 2 → ℝ) → ℂ) (s : Fin 3 → ℝ) : ℂ :=
  ∫ y, U₀ y * exp (-(I * k * (s ⬝ᵥ screenPoint y : ℝ)))

/-- **The kernel far away**: `R e^{-ikR} K(Rs - y) → -(ik s_z/2π) e^{-ik s·y}` for a point `y`
of the plane of the screen. -/
theorem tendsto_farField_diffractionKernel (k : ℝ) {s : Fin 3 → ℝ} (hs : radius s = 1)
    {y : Fin 3 → ℝ} (hy : y 2 = 0) :
    Tendsto (fun R : ℝ => R * exp (-(I * k * R)) * diffractionKernel k (R • s - y)) atTop
      (𝓝 (-(I * k * s 2 / (2 * π)) * exp (-(I * k * (s ⬝ᵥ y : ℝ))))) := by
  have hdiv := tendsto_radius_smul_sub_div hs y
  have hinv : Tendsto (fun R : ℝ => (radius (R • s - y))⁻¹) atTop (𝓝 0) := by
    have h := (hdiv.inv₀ one_ne_zero).mul tendsto_inv_atTop_zero
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [inv_div, div_mul_eq_mul_div, mul_inv_cancel₀ hR.ne', one_div]
  have h1 : Tendsto (fun R : ℝ => (((radius (R • s - y) / R)⁻¹ * (s 2 / (2 * π)) : ℝ) : ℂ))
      atTop (𝓝 ((1⁻¹ * (s 2 / (2 * π)) : ℝ) : ℂ)) :=
    (continuous_ofReal.tendsto _).comp ((hdiv.inv₀ one_ne_zero).mul_const _)
  have h2 := ((continuous_ofReal.tendsto _).comp hinv).sub_const (I * k)
  have h := (h1.mul h2).mul (tendsto_farField_pointWave k hs y)
  have e : ((1⁻¹ * (s 2 / (2 * π)) : ℝ) : ℂ) * (((0 : ℝ) : ℂ) - I * k)
        * exp (-(I * k * (s ⬝ᵥ y : ℝ)))
      = -(I * k * s 2 / (2 * π)) * exp (-(I * k * (s ⬝ᵥ y : ℝ))) := by
    push_cast
    ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hdiv.eventually_const_lt one_pos] with R hR hq
  have hr : radius (R • s - y) ≠ 0 := fun h0 => by
    rw [h0, zero_div] at hq
    exact hq.false
  have h2' : (R • s - y) 2 = R * s 2 := by
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hy, sub_zero]
  have e' : (radius (R • s - y) / R)⁻¹ * (s 2 / (2 * π))
      = (R • s - y) 2 / (2 * π * radius (R • s - y)) := by
    rw [h2']
    field_simp
  rw [diffractionKernel_eq_mul_pointWave k (mt radius_eq_zero.2 hr), Function.comp_apply, e']
  ring

/-- **Fraunhofer's limit**: `R e^{-ikR} U(Rs) → -(ik s_z/2π) ∫ U₀(y) e^{-ik s·y} dy`. -/
theorem tendsto_farField_screenField (k : ℝ) {K : Set (Fin 2 → ℝ)} (hK : IsCompact K)
    {U₀ : (Fin 2 → ℝ) → ℂ} (hU : Integrable U₀) (h0 : ∀ y ∉ K, U₀ y = 0) {s : Fin 3 → ℝ}
    (hs : radius s = 1) (hs2 : 0 < s 2) :
    Tendsto (fun R : ℝ => R * exp (-(I * k * R)) * screenField k U₀ (R • s)) atTop
      (𝓝 (-(I * k * s 2 / (2 * π)) * apertureFourier k U₀ s)) := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (f := fun y => radius (screenPoint y)) (by fun_prop)
  set F : ℝ → (Fin 2 → ℝ) → ℂ := fun R y =>
    R * exp (-(I * k * R)) * diffractionKernel k (R • s - screenPoint y) * U₀ y with hF
  set f : (Fin 2 → ℝ) → ℂ := fun y =>
    -(I * k * s 2 / (2 * π)) * (U₀ y * exp (-(I * k * (s ⬝ᵥ screenPoint y : ℝ)))) with hf
  have hne : ∀ R : ℝ, 0 < R → ∀ y, R • s - screenPoint y ≠ 0 := fun R hR y =>
    sub_screenPoint_ne_zero (by rw [Pi.smul_apply, smul_eq_mul]; exact (mul_pos hR hs2).ne') y
  have hlim : ∀ y, Tendsto (fun R => F R y) atTop (𝓝 (f y)) := by
    intro y
    have h := (tendsto_farField_diffractionKernel k hs
      (show screenPoint y 2 = 0 by simp [screenPoint])).mul_const (U₀ y)
    have e : -(I * k * s 2 / (2 * π)) * exp (-(I * k * (s ⬝ᵥ screenPoint y : ℝ))) * U₀ y
        = f y := by
      simp only [hf]
      ring
    rwa [e] at h
  have hbound : ∀ᶠ R : ℝ in atTop, ∀ y,
      ‖F R y‖ ≤ s 2 / (2 * π) * 4 * (1 + |k|) * ‖U₀ y‖ := by
    filter_upwards [eventually_ge_atTop (2 * |M| + 2)] with R hR y
    by_cases hy : y ∈ K
    swap
    · simp [hF, h0 y hy]
    have hR0 : 0 < R := by
      have := abs_nonneg M
      linarith
    have hyM : radius (screenPoint y) ≤ |M| := by
      have h := hM y hy
      rw [Real.norm_of_nonneg (radius_nonneg _)] at h
      exact h.trans (le_abs_self M)
    have hr : R / 2 ≤ radius (R • s - screenPoint y) := by
      have h := (abs_le.1 (abs_radius_smul_sub_sub_le hs hR0.le (screenPoint y))).1
      have := abs_nonneg M
      linarith
    have hr0 : 0 < radius (R • s - screenPoint y) := (half_pos hR0).trans_le hr
    have h1 : R / radius (R • s - screenPoint y) ≤ 2 := by
      rw [div_le_iff₀ hr0]
      linarith
    have h2 : ‖(((radius (R • s - screenPoint y))⁻¹ : ℝ) : ℂ) - I * k‖ ≤ 1 + |k| := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_real, Real.norm_of_nonneg (inv_nonneg.2 hr0.le)]
        refine inv_le_one_of_one_le₀ (le_trans ?_ hr)
        have := abs_nonneg M
        linarith
      · rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
    have hs20 : 0 ≤ s 2 / (2 * π) := div_nonneg hs2.le Real.two_pi_pos.le
    have h3 : (R • s - screenPoint y) 2 = R * s 2 := by
      rw [sub_screenPoint_apply_two, Pi.smul_apply, smul_eq_mul]
    have hpw : ‖pointWave k (R • s - screenPoint y)‖ = (radius (R • s - screenPoint y))⁻¹ := by
      rw [pointWave, norm_div, mul_assoc, ← ofReal_mul, norm_exp_I_mul_ofReal, norm_real,
        Real.norm_of_nonneg hr0.le, one_div]
    have he : ‖exp (-(I * k * R))‖ = 1 := by
      rw [show -(I * k * R) = I * ((-(k * R) : ℝ) : ℂ) by push_cast; ring, norm_exp_I_mul_ofReal]
    have e : ‖F R y‖ = s 2 / (2 * π) * (R / radius (R • s - screenPoint y)) ^ 2
        * ‖(((radius (R • s - screenPoint y))⁻¹ : ℝ) : ℂ) - I * k‖ * ‖U₀ y‖ := by
      simp only [hF]
      rw [diffractionKernel_eq_mul_pointWave k (hne R hR0 y), h3, norm_mul, norm_mul, norm_mul,
        norm_mul, norm_mul, he, hpw, norm_real, norm_real, Real.norm_of_nonneg hR0.le,
        Real.norm_of_nonneg (div_nonneg (mul_nonneg hR0.le hs2.le) (by positivity))]
      field_simp
    rw [e]
    have h4 : (R / radius (R • s - screenPoint y)) ^ 2 ≤ 4 :=
      (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (by norm_num)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left h4 hs20) h2 (norm_nonneg _)
        (mul_nonneg hs20 (by norm_num))) (norm_nonneg _)
  have hmeas : ∀ᶠ R : ℝ in atTop, AEStronglyMeasurable (F R) volume := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hcont : Continuous fun y => diffractionKernel k (R • s - screenPoint y) :=
      (contDiffOn_diffractionKernel k (n := 0)).continuousOn.comp_continuous
        (by fun_prop) (hne R hR)
    exact (hcont.aestronglyMeasurable.const_mul _).mul hU.aestronglyMeasurable
  have h := tendsto_integral_filter_of_dominated_convergence _ hmeas
    (hbound.mono fun R hR => ae_of_all _ hR) (hU.norm.const_mul _) (ae_of_all _ hlim)
  have e1 : ∫ y, f y = -(I * k * s 2 / (2 * π)) * apertureFourier k U₀ s := by
    simp only [hf, apertureFourier, integral_const_mul]
  rw [e1] at h
  refine h.congr fun R => ?_
  simp only [hF, screenField, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  ring

end PhysicsMath.Optics.Diffraction
