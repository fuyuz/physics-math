module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.Mathematics.GaussianMoment

/-!
# The Fisher information of a Gaussian density

For the density `p(x) = e^{-((x - μ)/w)²}/(√π w)` with the variance `σ² = w²/2`, moving the centre
`μ(θ)` gives `∫ (∂_θ p)²/p dx = μ'²/σ²`. The mean of `x` is `μ`, so `x` itself is an unbiased
estimate of the centre with the variance `σ²`. Pure analysis; no physical assumption is used.

## Main results
- `hasDerivAt_gaussianDensity`, `integral_gaussianDensity_fisher`
- `integral_mul_gaussianDensity`, `integral_sq_sub_mul_gaussianDensity`
-/

@[expose] public section

open MeasureTheory Real

namespace PhysicsMath.Mathematics

/-- The Gaussian density with the centre `μ` and the width `w`, of variance `w²/2`. -/
noncomputable def gaussianDensity (μ w x : ℝ) : ℝ := (√π * w)⁻¹ * exp (-((x - μ) / w) ^ 2)

theorem gaussianDensity_pos {w : ℝ} (hw : 0 < w) (μ x : ℝ) : 0 < gaussianDensity μ w x :=
  mul_pos (inv_pos.mpr (mul_pos (sqrt_pos.mpr pi_pos) hw)) (exp_pos _)

/-- The derivative with respect to a parameter that moves the centre. -/
theorem hasDerivAt_gaussianDensity {μ : ℝ → ℝ} {μ' θ w : ℝ} (hμ : HasDerivAt μ μ' θ) (x : ℝ) :
    HasDerivAt (fun t => gaussianDensity (μ t) w x)
      (gaussianDensity (μ θ) w x * (2 * (x - μ θ) / w ^ 2 * μ')) θ := by
  have h := (((((hμ.const_sub x).div_const w).pow 2).neg).exp).const_mul (√π * w)⁻¹
  refine h.congr_deriv ?_
  simp only [gaussianDensity, Pi.neg_apply, Pi.pow_apply]
  push_cast
  ring

private theorem integral_sq_sub_mul_exp {w : ℝ} (hw : 0 < w) (μ : ℝ) :
    ∫ x, (x - μ) ^ 2 * exp (-((x - μ) / w) ^ 2) = √π * w * (w ^ 2 / 2) := by
  rw [integral_sub_right_eq_self (fun y => y ^ 2 * exp (-(y / w) ^ 2)) μ]
  have h : ∀ y : ℝ, exp (-(y / w) ^ 2) = exp (-(w ^ 2)⁻¹ * y ^ 2) := fun y => by
    rw [div_pow, neg_mul, inv_mul_eq_div]
  simp only [h]
  rw [integral_sq_mul_exp_neg_mul_sq (inv_pos.mpr (pow_pos hw 2)), div_inv_eq_mul,
    sqrt_mul pi_pos.le, sqrt_sq hw.le]
  field_simp

/-- The variance of the Gaussian density is `w²/2`. -/
theorem integral_sq_sub_mul_gaussianDensity {w : ℝ} (hw : 0 < w) (μ : ℝ) :
    ∫ x, (x - μ) ^ 2 * gaussianDensity μ w x = w ^ 2 / 2 := by
  have h : ∀ x, (x - μ) ^ 2 * gaussianDensity μ w x
      = (√π * w)⁻¹ * ((x - μ) ^ 2 * exp (-((x - μ) / w) ^ 2)) := fun x => by
    rw [gaussianDensity]
    ring
  simp only [h]
  rw [integral_const_mul, integral_sq_sub_mul_exp hw,
    inv_mul_cancel_left₀ (mul_pos (sqrt_pos.mpr pi_pos) hw).ne']

/-- The mean of the Gaussian density is its centre. -/
theorem integral_mul_gaussianDensity {w : ℝ} (hw : 0 < w) (μ : ℝ) :
    ∫ x, x * gaussianDensity μ w x = μ := by
  have hb : 0 < (w ^ 2)⁻¹ := inv_pos.mpr (pow_pos hw 2)
  have hg : ∀ x, gaussianDensity μ w x
      = (√π * w)⁻¹ * exp (-(w ^ 2)⁻¹ * (x - μ) ^ 2) := fun x => by
    have h : -(w ^ 2)⁻¹ * (x - μ) ^ 2 = -((x - μ) / w) ^ 2 := by ring
    rw [gaussianDensity, h]
  have hi0 : Integrable fun y : ℝ => (√π * w)⁻¹ * exp (-(w ^ 2)⁻¹ * y ^ 2) :=
    (integrable_exp_neg_mul_sq hb).const_mul _
  have hi1 : Integrable fun y : ℝ => y * ((√π * w)⁻¹ * exp (-(w ^ 2)⁻¹ * y ^ 2)) := by
    refine ((integrable_mul_exp_neg_mul_sq hb).const_mul (√π * w)⁻¹).congr
      (Filter.Eventually.of_forall fun y => ?_)
    exact mul_left_comm _ _ _
  have hodd : ∫ y : ℝ, y * ((√π * w)⁻¹ * exp (-(w ^ 2)⁻¹ * y ^ 2)) = 0 := by
    have h := integral_neg_eq_self
      (fun y : ℝ => y * ((√π * w)⁻¹ * exp (-(w ^ 2)⁻¹ * y ^ 2))) volume
    simp only [neg_sq, neg_mul, integral_neg] at h ⊢
    linarith
  have hnorm : ∫ y : ℝ, (√π * w)⁻¹ * exp (-(w ^ 2)⁻¹ * y ^ 2) = 1 := by
    rw [integral_const_mul, integral_gaussian, div_inv_eq_mul, sqrt_mul pi_pos.le,
      sqrt_sq hw.le, inv_mul_cancel₀ (mul_pos (sqrt_pos.mpr pi_pos) hw).ne']
  simp only [hg]
  rw [← integral_add_right_eq_self _ μ]
  simp only [add_sub_cancel_right, add_mul]
  rw [integral_add hi1 (hi0.const_mul μ), hodd, integral_const_mul, hnorm, zero_add, mul_one]

/-- **The Fisher information about a parameter that moves the centre** is `μ'²/σ²`, with
`σ² = w²/2`. -/
theorem integral_gaussianDensity_fisher {w : ℝ} (hw : 0 < w) (μ μ' : ℝ) :
    ∫ x, (gaussianDensity μ w x * (2 * (x - μ) / w ^ 2 * μ')) ^ 2 / gaussianDensity μ w x
      = μ' ^ 2 / (w ^ 2 / 2) := by
  have h : ∀ x, (gaussianDensity μ w x * (2 * (x - μ) / w ^ 2 * μ')) ^ 2 / gaussianDensity μ w x
      = (2 * μ' / w ^ 2) ^ 2 * ((x - μ) ^ 2 * gaussianDensity μ w x) := fun x => by
    have := (gaussianDensity_pos hw μ x).ne'
    field_simp
  simp only [h]
  rw [integral_const_mul, integral_sq_sub_mul_gaussianDensity hw]
  have := hw.ne'
  field_simp

end PhysicsMath.Mathematics
