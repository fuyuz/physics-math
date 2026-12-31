module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.EllipsoidPairIntegral
public import PhysicsMath.Mathematics.SphereZonal

/-!
# The area of an ellipsoid

The area of a parametrized surface is `∬ |∂_θ r × ∂_φ r| dθ dφ`. For the image of the sphere of
radius `R` under a matrix `A` with `det A ≠ 0` the area element is transformed by the cofactor
matrix, `(Au) × (Av) = det A · A⁻ᵀ(u × v)` (Nanson), and the area is `4π R² |det A|` times the
average of `|A⁻ᵀn|` over the unit sphere. Pure mathematics; no physical assumption is used.

## Main definitions
- `surfaceArea r`: the area of the surface `r(θ, φ)`, `0 ≤ θ ≤ π`, `-π ≤ φ ≤ π`
- `sphereParam R θ φ`: the sphere of radius `R` in spherical coordinates
- `areaMean A`: the average of `|A⁻ᵀn|` over the unit sphere

## Main results
- `crossProduct_mulVec`: Nanson's formula
- `surfaceArea_mulVec_sphereParam`
-/

@[expose] public section

open MeasureTheory Set Real Matrix
open scoped Matrix

namespace PhysicsMath.Mathematics

variable {A : Matrix (Fin 3) (Fin 3) ℝ}

/-- The average `(4π)⁻¹ ∫ |A⁻ᵀn| dn` over the unit sphere. -/
noncomputable def areaMean (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (4 * π)⁻¹ * ∫ n, radius (A⁻¹ᵀ *ᵥ n) ∂sphereMeasure 3

/-- The **area of a parametrized surface** `r(θ, φ)` with `0 ≤ θ ≤ π` and `-π ≤ φ ≤ π`. It is
meant for differentiable `r`. -/
noncomputable def surfaceArea (r : ℝ → ℝ → Space3) : ℝ :=
  ∫ θ in (0 : ℝ)..π, ∫ φ in (-π)..π,
    radius (crossProduct (deriv (fun t => r t φ) θ) (deriv (fun p => r θ p) φ))

/-- The sphere of radius `R` in spherical coordinates. -/
noncomputable def sphereParam (R θ φ : ℝ) : Space3 :=
  ![R * (sin θ * cos φ), R * (sin θ * sin φ), R * cos θ]

/-- **Nanson's formula**: `Mᵀ((Mu) × (Mv)) = det M · (u × v)`. -/
theorem transpose_mulVec_crossProduct_mulVec (M : Matrix (Fin 3) (Fin 3) ℝ) (u v : Space3) :
    Mᵀ *ᵥ crossProduct (M *ᵥ u) (M *ᵥ v) = M.det • crossProduct u v := by
  ext i
  fin_cases i <;>
    simp [cross_apply, det_fin_three, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- **Nanson's formula** for an invertible matrix. -/
theorem crossProduct_mulVec (hA : A.det ≠ 0) (u v : Space3) :
    crossProduct (A *ᵥ u) (A *ᵥ v) = A.det • (A⁻¹ᵀ *ᵥ crossProduct u v) := by
  have h : A⁻¹ᵀ * Aᵀ = 1 := by
    rw [← transpose_mul, mul_nonsing_inv _ hA.isUnit, transpose_one]
  have := congrArg (A⁻¹ᵀ *ᵥ ·) (transpose_mulVec_crossProduct_mulVec A u v)
  simpa only [mulVec_mulVec, h, one_mulVec, mulVec_smul] using this

private theorem hasDerivAt_vec3 {f g h : ℝ → ℝ} {f' g' h' x : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) (hh : HasDerivAt h h' x) :
    HasDerivAt (fun t => (![f t, g t, h t] : Space3)) ![f', g', h'] x := by
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i <;> assumption

theorem hasDerivAt_sphereParam_theta (R θ φ : ℝ) :
    HasDerivAt (fun t => sphereParam R t φ)
      ![R * (cos θ * cos φ), R * (cos θ * sin φ), R * -sin θ] θ :=
  hasDerivAt_vec3 (((hasDerivAt_sin θ).mul_const _).const_mul R)
    (((hasDerivAt_sin θ).mul_const _).const_mul R) ((hasDerivAt_cos θ).const_mul R)

theorem hasDerivAt_sphereParam_phi (R θ φ : ℝ) :
    HasDerivAt (fun p => sphereParam R θ p)
      ![R * (sin θ * -sin φ), R * (sin θ * cos φ), 0] φ :=
  hasDerivAt_vec3 (((hasDerivAt_cos φ).const_mul _).const_mul R)
    (((hasDerivAt_sin φ).const_mul _).const_mul R) (hasDerivAt_const _ _)

/-- The area element of the sphere points along the radius. -/
private theorem crossProduct_sphere (R θ φ : ℝ) :
    crossProduct ![R * (cos θ * cos φ), R * (cos θ * sin φ), R * -sin θ]
      ![R * (sin θ * -sin φ), R * (sin θ * cos φ), 0]
      = (R ^ 2 * sin θ) • sphereParam 1 θ φ := by
  have h := sin_sq_add_cos_sq φ
  ext i
  fin_cases i <;> simp [cross_apply, sphereParam]
  · ring
  · ring
  · linear_combination R ^ 2 * cos θ * sin θ * h

theorem radius_crossProduct_mulVec_sphereParam (hA : A.det ≠ 0) (R φ : ℝ) {θ : ℝ}
    (hθ : 0 ≤ sin θ) :
    radius (crossProduct (deriv (fun t => A *ᵥ sphereParam R t φ) θ)
        (deriv (fun p => A *ᵥ sphereParam R θ p) φ))
      = R ^ 2 * |A.det| * (radius (A⁻¹ᵀ *ᵥ sphereParam 1 θ φ) * sin θ) := by
  have hm : ∀ {r : ℝ → Space3} {r' : Space3} {x : ℝ}, HasDerivAt r r' x →
      HasDerivAt (fun t => A *ᵥ r t) (A *ᵥ r') x := fun h =>
    (LinearMap.toContinuousLinearMap A.toLin').hasFDerivAt.comp_hasDerivAt _ h
  rw [(hm (hasDerivAt_sphereParam_theta R θ φ)).deriv,
    (hm (hasDerivAt_sphereParam_phi R θ φ)).deriv, crossProduct_mulVec hA, crossProduct_sphere,
    mulVec_smul, smul_smul, radius_smul, abs_mul, abs_mul, abs_of_nonneg hθ,
    abs_of_nonneg (sq_nonneg R)]
  ring

/-- The integral over the sphere in spherical coordinates. -/
theorem integral_sphereParam {F : Space3 → ℝ} (hF : Continuous F) :
    ∫ θ in (0 : ℝ)..π, (∫ φ in (-π)..π, F (sphereParam 1 θ φ)) * sin θ
      = ∫ n, F n ∂sphereMeasure 3 := by
  set G : ℝ → ℝ := fun z => ∫ φ in (-π)..π, F (spherePoint z φ) with hG
  have hsp : Continuous fun p : ℝ × ℝ => spherePoint p.1 p.2 := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [spherePoint] <;> fun_prop
  have hGc : Continuous G :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun z φ => F (spherePoint z φ)) (hF.comp hsp) _ _
  have h1 : ∀ θ ∈ uIcc (0 : ℝ) π, (∫ φ in (-π)..π, F (sphereParam 1 θ φ)) * sin θ
      = -((G ∘ cos) θ * -sin θ) := by
    intro θ hθ
    rw [uIcc_of_le pi_pos.le] at hθ
    have hs : √(1 - cos θ ^ 2) = sin θ := by
      rw [← abs_sin_eq_sqrt_one_sub_cos_sq, abs_of_nonneg (sin_nonneg_of_mem_Icc hθ)]
    have e : ∀ φ, sphereParam 1 θ φ = spherePoint (cos θ) φ := by
      intro φ
      simp only [sphereParam, spherePoint, hs, one_mul]
    simp only [e, hG, Function.comp]
    ring
  rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_mul_deriv (fun θ _ => hasDerivAt_cos θ)
      (by fun_prop) hGc, cos_zero, cos_pi, ← intervalIntegral.integral_symm,
    integral_sphereMeasure_three_eq hF]

/-- **The area of the image of a sphere** under an invertible matrix. -/
theorem surfaceArea_mulVec_sphereParam (hA : A.det ≠ 0) (R : ℝ) :
    surfaceArea (fun θ φ => A *ᵥ sphereParam R θ φ)
      = 4 * π * R ^ 2 * |A.det| * areaMean A := by
  have hc : Continuous fun n : Space3 => radius (A⁻¹ᵀ *ᵥ n) := by
    have h : Continuous fun n : Space3 => A⁻¹ᵀ *ᵥ n :=
      Continuous.matrix_mulVec continuous_const continuous_id
    unfold radius radiusSq
    fun_prop
  have h : ∀ θ ∈ uIcc (0 : ℝ) π, (∫ φ in (-π)..π,
      radius (crossProduct (deriv (fun t => A *ᵥ sphereParam R t φ) θ)
        (deriv (fun p => A *ᵥ sphereParam R θ p) φ)))
      = R ^ 2 * |A.det|
        * ((∫ φ in (-π)..π, radius (A⁻¹ᵀ *ᵥ sphereParam 1 θ φ)) * sin θ) := by
    intro θ hθ
    rw [uIcc_of_le pi_pos.le] at hθ
    simp only [radius_crossProduct_mulVec_sphereParam hA R _ (sin_nonneg_of_mem_Icc hθ),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  rw [surfaceArea, intervalIntegral.integral_congr h, intervalIntegral.integral_const_mul,
    integral_sphereParam hc, areaMean]
  have := pi_ne_zero
  field_simp

theorem areaMean_one : areaMean 1 = 1 := by
  have h : ∀ᵐ n ∂sphereMeasure 3, radius ((1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ᵀ *ᵥ n) = 1 := by
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
    rw [inv_one, transpose_one, one_mulVec, radius, radiusSq_eq_dotProduct, hn, Real.sqrt_one]
  rw [areaMean, integral_congr_ae h, integral_const, sphereMeasure_three_real_univ, smul_eq_mul,
    mul_one, inv_mul_cancel₀ (by positivity)]

end PhysicsMath.Mathematics
