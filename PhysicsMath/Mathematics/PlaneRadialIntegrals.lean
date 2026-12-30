module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.Mathematics.Radius

/-!
# Radial integrals over the plane, and the Poisson kernel of the half space

`∫_{ℝ²} f(|y|) dy = 2π ∫_0^∞ r f(r) dr` for `ℝ² = Fin 2 → ℝ` with the Euclidean length
`radius`, and the integral of `1/(2π (1 + |y|²)^{3/2})` is `1`. Pure analysis; no physical
assumption is used.

## Main results
- `integral_comp_radius_fin_two`
- `integral_poissonKernel`: the Poisson kernel of the half space has mass one
-/

@[expose] public section

open MeasureTheory Set Filter Real
open scoped Topology

namespace PhysicsMath.Mathematics

/-- **Polar coordinates**: `∫ f(|y|) dy = 2π ∫_0^∞ r f(r) dr` in the plane. -/
theorem integral_comp_radius_fin_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ y : Fin 2 → ℝ, f (radius y) = (2 * π) • ∫ r in Ioi (0 : ℝ), r • f r := by
  have h : ∫ y : Fin 2 → ℝ, f (radius y) = ∫ x : EuclideanSpace ℝ (Fin 2), f ‖x‖ := by
    rw [← (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding]
    simp only [radius_eq_norm]
  have hball : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = π := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow,
      one_mul]
    exact ENNReal.toReal_ofReal pi_pos.le
  rw [h, integral_fun_norm_addHaar volume, finrank_euclideanSpace_fin, hball,
    show (2 : ℕ) - 1 = 1 from rfl, two_nsmul, two_mul, add_smul]
  simp only [pow_one]

/-- The Poisson kernel `1/(2π (1 + |y|²)^{3/2})` of the half space at height one. -/
noncomputable def poissonKernel (y : Fin 2 → ℝ) : ℝ :=
  (2 * π * √(1 + radiusSq y) ^ 3)⁻¹

theorem poissonKernel_nonneg (y : Fin 2 → ℝ) : 0 ≤ poissonKernel y := by
  unfold poissonKernel
  positivity

theorem continuous_poissonKernel : Continuous poissonKernel := by
  refine Continuous.inv₀ (by fun_prop) fun y => ?_
  have : 0 < 1 + radiusSq y := add_pos_of_pos_of_nonneg one_pos (radiusSq_nonneg y)
  positivity

/-- **The Poisson kernel has mass one**. -/
theorem integral_poissonKernel : ∫ y, poissonKernel y = 1 := by
  have h : ∫ y, poissonKernel y
      = ∫ y : Fin 2 → ℝ, (fun r => (2 * π * √(1 + r ^ 2) ^ 3)⁻¹) (radius y) := by
    simp only [poissonKernel, radius_sq]
  rw [h, integral_comp_radius_fin_two fun r : ℝ => (2 * π * √(1 + r ^ 2) ^ 3)⁻¹]
  have hint : ∫ r in Ioi (0 : ℝ), r • (2 * π * √(1 + r ^ 2) ^ 3)⁻¹ = (2 * π)⁻¹ := by
    have hd : ∀ r : ℝ, HasDerivAt (fun r => -(2 * π)⁻¹ * (√(1 + r ^ 2))⁻¹)
        (r * (2 * π * √(1 + r ^ 2) ^ 3)⁻¹) r := by
      intro r
      have h1 : 0 < 1 + r ^ 2 := by positivity
      have hs : 0 < √(1 + r ^ 2) := sqrt_pos.2 h1
      have h2 := (((hasDerivAt_pow 2 r).const_add 1).sqrt h1.ne').inv hs.ne'
      refine (h2.const_mul (-(2 * π)⁻¹)).congr_deriv ?_
      have := pi_pos.ne'
      have := hs.ne'
      field_simp
      norm_num
    have hlim : Tendsto (fun r : ℝ => -(2 * π)⁻¹ * (√(1 + r ^ 2))⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ => √(1 + r ^ 2)) atTop atTop :=
        tendsto_sqrt_atTop.comp
          (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero))
      simpa using h1.inv_tendsto_atTop.const_mul (-(2 * π)⁻¹)
    simp only [smul_eq_mul]
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ => hd r)
      (fun r (hr : 0 < r) => by positivity) hlim]
    norm_num
  rw [hint, smul_eq_mul, mul_inv_cancel₀ two_pi_pos.ne']

theorem integrable_poissonKernel : Integrable poissonKernel :=
  Integrable.of_integral_ne_zero (by rw [integral_poissonKernel]; exact one_ne_zero)

end PhysicsMath.Mathematics
