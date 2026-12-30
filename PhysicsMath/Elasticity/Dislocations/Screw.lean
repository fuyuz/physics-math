module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import PhysicsMath.Elasticity.Linear.EnergyBalance
public import PhysicsMath.Elasticity.Statics.PlaneFields
public import PhysicsMath.Mathematics.AnnulusIntegrals

/-!
# The screw dislocation

Cut a body along a half plane, shift one side by `b` along the edge of the cut and glue the two
sides together. The displacement `b θ / 2π` is not single valued, but its gradient is: this file
works with the gradient, the **distortion**, and with local branches of the displacement. The stress
is `σ_yz + i σ_xz = mu b / (2π z)`, and the elastic energy per length diverges logarithmically both
at the core and at large distances.

## Physical assumptions
- The equation of equilibrium of linear elasticity (`Statics/Basic.lean`), in a body that fills all
  of space, outside the dislocation line.
- The energy per volume of Hooke's law.

## Main definitions
- `screwBranch b z₀`: the displacement along the line near the point `z₀`
- `screwGradient b z`, `screwDistortion b z`: the gradient of the displacement off the axis
- `screwEnergy lam mu b r₀ R`: the energy per length between the radii `r₀` and `R`

## Main results
- `isEquilibriumAt_screwBranch`, `antiplaneStress_screwBranch`,
  `gradient_antiplane_screwBranch`: off the axis the distortion is locally the gradient of an
  equilibrium displacement
- `integral_screwGradient_circle`: the line integral around the axis is `b`
- `not_exists_screwDisplacement`: there is no single-valued displacement
- `screwEnergy_eq`: `(mu b² / 4π) log (R / r₀)`
- `tendsto_screwEnergy_atTop`, `tendsto_screwEnergy_zero`

## Not covered
The core of the dislocation, where linear elasticity fails, and the boundaries of the body.

## References
- V. Volterra, *Sur l'équilibre des corps élastiques multiplement connexes*,
  Ann. Sci. Éc. Norm. Supér. **24**, 401 (1907)
-/

@[expose] public section

open Complex Filter MeasureTheory Set PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
  PhysicsMath.Elasticity.Linear PhysicsMath.Elasticity.Statics
open Real hiding log
open scoped Topology Matrix

namespace PhysicsMath.Elasticity.Dislocations

variable {b lam mu r₀ R : ℝ} {z z₀ : ℂ}

/-- The displacement `b θ / 2π` of a screw dislocation along the `z` axis near the point `z₀`,
where the angle `θ` is measured from the direction of `z₀`. -/
noncomputable def screwBranch (b : ℝ) (z₀ z : ℂ) : ℝ := b / (2 * π) * (log (z / z₀)).im

/-- The gradient `(∂_x w, ∂_y w) = b (-y, x) / (2π r²)` of the displacement of a screw
dislocation, written as a complex number `∂_x w + i ∂_y w`. It is single valued. -/
noncomputable def screwGradient (b : ℝ) (z : ℂ) : ℂ := (b / (2 * π) : ℝ) * (I * z / normSq z)

/-- The displacement gradient of a screw dislocation as a matrix. -/
noncomputable def screwDistortion (b : ℝ) (z : ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0; 0, 0, 0; (screwGradient b z).re, (screwGradient b z).im, 0]

/-- The displacement gradient falls off as `1/r`. -/
theorem norm_screwGradient (b : ℝ) (z : ℂ) :
    ‖screwGradient b z‖ = |b / (2 * π)| * ‖z‖⁻¹ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [screwGradient]
  have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  rw [screwGradient, Complex.norm_mul, norm_div, Complex.norm_mul, norm_I, one_mul, norm_real,
    norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (normSq_nonneg z), normSq_eq_norm_sq]
  field_simp

theorem screwGradient_re (b : ℝ) (z : ℂ) :
    (screwGradient b z).re = -(b / (2 * π) * z.im / normSq z) := by
  rw [screwGradient, re_ofReal_mul, div_ofReal_re, mul_re, I_re, I_im]
  ring

theorem screwGradient_im (b : ℝ) (z : ℂ) :
    (screwGradient b z).im = b / (2 * π) * z.re / normSq z := by
  rw [screwGradient, im_ofReal_mul, div_ofReal_im, mul_im, I_re, I_im]
  ring

/-- Near `z₀ ≠ 0` the branch of the angle is holomorphic: `screwBranch` is the imaginary part of
`(b / 2π) log (z / z₀)`, whose derivative is `b / (2π z)`. -/
theorem hasDerivAt_screwPotential (hz₀ : z₀ ≠ 0) (hz : z / z₀ ∈ slitPlane) :
    HasDerivAt (fun w => (b / (2 * π) : ℝ) * log (w / z₀)) ((b / (2 * π) : ℝ) / z) z := by
  have hz' : z ≠ 0 := fun h => by simp [h] at hz
  have h := ((hasDerivAt_id z).div_const z₀).clog (by simpa using hz)
  refine (h.const_mul ((b / (2 * π) : ℝ) : ℂ)).congr_deriv ?_
  simp only [id]
  field_simp

private theorem isOpen_branch (z₀ : ℂ) : IsOpen {w : ℂ | w / z₀ ∈ slitPlane} :=
  isOpen_slitPlane.preimage (continuous_id.div_const z₀)

private theorem differentiableOn_screwPotential (b mu : ℝ) (hz₀ : z₀ ≠ 0) :
    DifferentiableOn ℂ (fun w => (mu : ℂ) * ((b / (2 * π) : ℝ) * log (w / z₀)))
      {w | w / z₀ ∈ slitPlane} := fun _ hw =>
  ((hasDerivAt_screwPotential hz₀ hw).const_mul (mu : ℂ)).differentiableAt.differentiableWithinAt

private theorem screwBranch_eq (hmu : mu ≠ 0) :
    screwBranch b z₀ = fun w => ((mu : ℂ) * ((b / (2 * π) : ℝ) * log (w / z₀))).im / mu := by
  funext w
  rw [screwBranch, im_ofReal_mul, im_ofReal_mul]
  field_simp

/-- **A screw dislocation is in equilibrium** at every point near `z₀ ≠ 0`. -/
theorem isEquilibriumAt_screwBranch (lam : ℝ) (hmu : mu ≠ 0) (hz₀ : z₀ ≠ 0) {x : Event}
    (hx : complexCoord x / z₀ ∈ slitPlane) :
    IsEquilibriumAt lam mu (antiplane (screwBranch b z₀)) x := by
  rw [screwBranch_eq hmu]
  exact isEquilibriumAt_antiplane_im (differentiableOn_screwPotential b mu hz₀) (isOpen_branch z₀)
    hx mu

/-- The stresses of a screw dislocation: `σ_yz + i σ_xz = mu b / (2π z)`. -/
theorem antiplaneStress_screwBranch (lam : ℝ) (hmu : mu ≠ 0) (hz₀ : z₀ ≠ 0) {x : Event}
    (hx : complexCoord x / z₀ ∈ slitPlane) :
    antiplaneStress lam mu (screwBranch b z₀) x = mu * b / (2 * π * complexCoord x) := by
  rw [screwBranch_eq hmu,
    antiplaneStress_im hmu ((hasDerivAt_screwPotential hz₀ hx).const_mul (mu : ℂ))]
  push_cast
  ring

theorem hasFDerivAt_screwBranch (hz₀ : z₀ ≠ 0) (hz : z / z₀ ∈ slitPlane) :
    HasFDerivAt (screwBranch b z₀)
      ((screwGradient b z).re • reCLM + (screwGradient b z).im • imCLM) z := by
  have hz' : z ≠ 0 := fun h => by simp [h] at hz
  have h := imCLM.hasFDerivAt.comp z
    ((hasDerivAt_screwPotential (b := b) hz₀ hz).hasFDerivAt.restrictScalars ℝ)
  have hfun : screwBranch b z₀ = imCLM ∘ fun w => (b / (2 * π) : ℝ) * log (w / z₀) := by
    funext w
    simp only [screwBranch, Function.comp_apply, imCLM_apply, im_ofReal_mul]
  rw [hfun]
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have hn : normSq z ≠ 0 := (normSq_pos.2 hz').ne'
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, imCLM_apply, _root_.add_apply,
    _root_.smul_apply, reCLM_apply, smul_eq_mul]
  rw [show v * (((b / (2 * π) : ℝ) : ℂ) / z) = ((b / (2 * π) : ℝ) : ℂ) * (v / z) by ring,
    im_ofReal_mul, div_im, screwGradient_re, screwGradient_im]
  ring

/-- The displacement gradient of the branch is `screwDistortion`: the distortion is **compatible**,
locally the gradient of a displacement. -/
theorem gradient_antiplane_screwBranch (hz₀ : z₀ ≠ 0) {x : Event}
    (hx : complexCoord x / z₀ ∈ slitPlane) :
    gradient (antiplane (screwBranch b z₀)) x = screwDistortion b (complexCoord x) := by
  have h := hasFDerivAt_screwBranch (b := b) hz₀ hx
  rw [antiplane, gradient_planeDisp (differentiableAt_const _) (differentiableAt_const _)
    h.differentiableAt, screwDistortion]
  simp [xDeriv, yDeriv, h.fderiv]

/-- The line integral of the distortion around the axis, along a circle of any radius `r ≠ 0`, is
the **Burgers vector** `b`. -/
theorem integral_screwGradient_circle {r : ℝ} (hr : r ≠ 0) :
    ∫ θ in (0 : ℝ)..2 * π, ((screwGradient b (circleMap 0 r θ)).re * (-(r * Real.sin θ))
      + (screwGradient b (circleMap 0 r θ)).im * (r * Real.cos θ)) = b := by
  have h : ∀ θ : ℝ, (screwGradient b (circleMap 0 r θ)).re * (-(r * Real.sin θ))
      + (screwGradient b (circleMap 0 r θ)).im * (r * Real.cos θ) = b / (2 * π) := by
    intro θ
    have hre : (circleMap 0 r θ).re = r * Real.cos θ := by simp [circleMap, exp_ofReal_mul_I_re]
    have him : (circleMap 0 r θ).im = r * Real.sin θ := by simp [circleMap, exp_ofReal_mul_I_im]
    have hn : normSq (circleMap 0 r θ) = r ^ 2 := by
      rw [normSq_eq_norm_sq, norm_circleMap_zero, sq_abs]
    rw [screwGradient_re, screwGradient_im, hre, him, hn]
    field_simp
    linear_combination b * Real.sin_sq_add_cos_sq θ
  simp only [h, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp

/-- **There is no single-valued displacement** with the distortion of a screw dislocation,
`b ≠ 0`. -/
theorem not_exists_screwDisplacement (hb : b ≠ 0) :
    ¬∃ w : ℂ → ℝ, ∀ z ≠ 0, HasFDerivAt w
      ((screwGradient b z).re • reCLM + (screwGradient b z).im • imCLM) z := by
  rintro ⟨w, hw⟩
  have hd : ∀ θ : ℝ, HasDerivAt (fun t => w (circleMap 0 1 t))
      ((screwGradient b (circleMap 0 1 θ)).re * (-(1 * Real.sin θ))
        + (screwGradient b (circleMap 0 1 θ)).im * (1 * Real.cos θ)) θ := by
    intro θ
    refine ((hw _ (circleMap_ne_center one_ne_zero)).comp_hasDerivAt θ
      (hasDerivAt_circleMap 0 1 θ)).congr_deriv ?_
    simp [circleMap, exp_mul_I, cos_ofReal_re, sin_ofReal_re, cos_ofReal_im, sin_ofReal_im]
  have hcont : Continuous fun θ : ℝ => (screwGradient b (circleMap 0 1 θ)).re
      * (-(1 * Real.sin θ)) + (screwGradient b (circleMap 0 1 θ)).im * (1 * Real.cos θ) := by
    have hg : Continuous fun θ : ℝ => screwGradient b (circleMap 0 1 θ) := by
      unfold screwGradient
      have hn : ∀ θ : ℝ, (normSq (circleMap 0 1 θ) : ℂ) ≠ 0 := fun θ =>
        ofReal_ne_zero.2 (normSq_pos.2 (circleMap_ne_center one_ne_zero)).ne'
      exact continuous_const.mul ((continuous_const.mul (continuous_circleMap 0 1)).div
        (continuous_ofReal.comp (continuous_normSq.comp (continuous_circleMap 0 1))) hn)
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * π)
    (fun θ _ => hd θ) (hcont.intervalIntegrable _ _)
  rw [integral_screwGradient_circle one_ne_zero,
    show circleMap 0 1 (2 * π) = circleMap 0 1 0 by
      simpa using periodic_circleMap 0 1 0, sub_self] at h
  exact hb h

/-- The elastic energy per length of a screw dislocation between the radii `r₀` and `R`. -/
noncomputable def screwEnergy (lam mu b r₀ R : ℝ) : ℝ :=
  ∫ z in annulus r₀ R, hookeEnergy lam mu (screwDistortion b z)

/-- The energy density `mu b²/(8π² r²)` of a screw dislocation. -/
theorem hookeEnergy_screwDistortion (lam mu b : ℝ) (z : ℂ) :
    hookeEnergy lam mu (screwDistortion b z) = mu * b ^ 2 / (8 * π ^ 2) * (‖z‖ ^ 2)⁻¹ := by
  have h : hookeEnergy lam mu (screwDistortion b z) = mu / 2 * normSq (screwGradient b z) := by
    rw [hookeEnergy_eq_components, normSq_apply]
    simp [screwDistortion]
    ring
  rcases eq_or_ne z 0 with rfl | hz
  · simp [h, screwGradient]
  have hn : normSq z ≠ 0 := (normSq_pos.2 hz).ne'
  rw [h, ← normSq_eq_norm_sq, normSq_apply (screwGradient b z), screwGradient_re,
    screwGradient_im]
  have h2 : normSq z = z.re * z.re + z.im * z.im := normSq_apply z
  field_simp
  linear_combination -(8 * mu * b ^ 2) * h2

/-- **The energy of a screw dislocation** per length between the radii `r₀` and `R` is
`(mu b² / 4π) log (R / r₀)`. -/
theorem screwEnergy_eq (h0 : 0 < r₀) (h : r₀ ≤ R) :
    screwEnergy lam mu b r₀ R = mu * b ^ 2 / (4 * π) * Real.log (R / r₀) := by
  simp only [screwEnergy, hookeEnergy_screwDistortion]
  rw [integral_const_mul, integral_annulus_inv_sq h0 h]
  field_simp
  ring

/-- The energy **diverges at large distances**: it depends on the size of the crystal. -/
theorem tendsto_screwEnergy_atTop (hmu : 0 < mu) (hb : b ≠ 0) (h0 : 0 < r₀) :
    Tendsto (screwEnergy lam mu b r₀) atTop atTop := by
  have h : Tendsto (fun R => mu * b ^ 2 / (4 * π) * Real.log (R / r₀)) atTop atTop :=
    (Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const h0)).const_mul_atTop (by positivity)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop r₀] with R hR
  rw [screwEnergy_eq h0 hR]

/-- The energy **diverges at the core**: linear elasticity cannot describe the line itself. -/
theorem tendsto_screwEnergy_zero (hmu : 0 < mu) (hb : b ≠ 0) (hR : 0 < R) :
    Tendsto (fun r₀ => screwEnergy lam mu b r₀ R) (𝓝[>] 0) atTop := by
  have h : Tendsto (fun r₀ => mu * b ^ 2 / (4 * π) * Real.log (R / r₀)) (𝓝[>] 0) atTop := by
    refine (Real.tendsto_log_atTop.comp ?_).const_mul_atTop (by positivity)
    exact (tendsto_inv_nhdsGT_zero.const_mul_atTop hR).congr fun x => (div_eq_mul_inv R x).symm
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  rw [screwEnergy_eq hr.1 hr.2.le]

end PhysicsMath.Elasticity.Dislocations
