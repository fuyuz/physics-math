module

public import Mathlib.MeasureTheory.Function.Jacobian
public import PhysicsMath.Mathematics.PseudoRiemannian.CoordinateChange
public import PhysicsMath.Mathematics.PseudoRiemannian.Variation.FirstVariation

/-!
# The Einstein–Hilbert density under a change of coordinates

`√|det g| (R + 2Λ)` is a scalar density: under `x = φ(y)` it picks up the factor `|det J|` of the
change of variables, so that its integral does not depend on the coordinates. Pure geometry; no
physical assumption is used.

## Main results
- `volumeDensity_pullback`, `hilbertDensity_pullback`
- `setIntegral_hilbertDensity_pullback`: if `φ` is injective on a region, the integral over the
  region equals the integral over its image

## Not covered
Manifolds with several charts.

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §83
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open MeasureTheory

namespace PhysicsMath.Mathematics.PseudoRiemannian.ChartMetric

variable {n : ℕ} (g : ChartMetric n) (φ : g.CoordChange) {y : Fin n → ℝ}

/-- `√|det g'| = |det J| √|det g|`. -/
theorem volumeDensity_pullback (y : Fin n → ℝ) :
    (g.pullback φ).volumeDensity y
      = |(jacobian φ.toFun y).det| * g.volumeDensity (φ.toFun y) := by
  have h : ((g.pullback φ).toFun y).det
      = (jacobian φ.toFun y).det ^ 2 * (g.toFun (φ.toFun y)).det := by
    change ((jacobian φ.toFun y)ᵀ * g.toFun (φ.toFun y) * jacobian φ.toFun y).det = _
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  rw [volumeDensity, volumeDensity, h, abs_mul, abs_pow, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (abs_nonneg _)]

/-- **`√|det g| (R + 2Λ)` is a scalar density.** -/
theorem hilbertDensity_pullback (Λ : ℝ) (hy : y ∈ φ.domain) :
    (g.pullback φ).hilbertDensity Λ y
      = |(jacobian φ.toFun y).det| * g.hilbertDensity Λ (φ.toFun y) := by
  rw [hilbertDensity, hilbertDensity, g.volumeDensity_pullback φ,
    g.scalarCurvature_pullback φ hy, mul_assoc]

/-- The determinant of the derivative of `φ` is the determinant of the Jacobian matrix. -/
theorem det_fderiv_eq_det_jacobian (hy : y ∈ φ.domain) :
    (fderiv ℝ φ.toFun y).det = (jacobian φ.toFun y).det := by
  have h : LinearMap.toMatrix' (fderiv ℝ φ.toFun y : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ)
      = jacobian φ.toFun y := by
    ext a b
    rw [LinearMap.toMatrix'_apply]
    have h1 := (hasFDerivAt_apply (𝕜 := ℝ) a (φ.toFun y)).comp y
      (φ.differentiableAt_toFun hy).hasFDerivAt
    change _ = fderiv ℝ ((fun f : Fin n → ℝ => f a) ∘ φ.toFun) y (Pi.single b 1)
    rw [h1.fderiv]
    rfl
  rw [← h, LinearMap.det_toMatrix']

/-- **The integral of `√|det g| (R + 2Λ)` over a region does not depend on the coordinates**: it
equals the integral over the image of the region, if `φ` is injective there. -/
theorem setIntegral_hilbertDensity_pullback (Λ : ℝ) {s : Set (Fin n → ℝ)} (hs : MeasurableSet s)
    (hsφ : s ⊆ φ.domain) (hinj : Set.InjOn φ.toFun s) :
    ∫ y in s, (g.pullback φ).hilbertDensity Λ y = ∫ x in φ.toFun '' s, g.hilbertDensity Λ x := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (f' := fderiv ℝ φ.toFun)
    (fun y hy => (φ.differentiableAt_toFun (hsφ hy)).hasFDerivAt.hasFDerivWithinAt) hinj]
  refine setIntegral_congr_fun hs fun y hy => ?_
  change _ = |(fderiv ℝ φ.toFun y).det| • g.hilbertDensity Λ (φ.toFun y)
  rw [g.det_fderiv_eq_det_jacobian φ (hsφ hy), g.hilbertDensity_pullback φ Λ (hsφ hy),
    smul_eq_mul]

end PhysicsMath.Mathematics.PseudoRiemannian.ChartMetric
