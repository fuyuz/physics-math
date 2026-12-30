module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import PhysicsMath.Mathematics.Radius

/-!
# Radial integrals over four-dimensional space

`∫_{ℝ⁴} f(|y|) dy = 2π² ∫_0^∞ r³ f(r) dr` for `ℝ⁴ = Fin 4 → ℝ` with the Euclidean length
`radius`, and `∫ ρ⁴ / (|y|² + ρ²)⁴ dy = π²/6`. Pure analysis; no physical assumption is used.

## Main results
- `integral_comp_radius_fin_four`
- `integral_inv_radiusSq_add_pow_four`, `integrable_inv_radiusSq_add_pow_four`
-/

@[expose] public section

open MeasureTheory Set Filter Real
open scoped Topology

namespace PhysicsMath.Mathematics

/-- **Polar coordinates**: `∫ f(|y|) dy = 2π² ∫_0^∞ r³ f(r) dr` in four dimensions. -/
theorem integral_comp_radius_fin_four {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ y : Fin 4 → ℝ, f (radius y) = (2 * π ^ 2) • ∫ r in Ioi (0 : ℝ), r ^ 3 • f r := by
  have h : ∫ y : Fin 4 → ℝ, f (radius y) = ∫ x : EuclideanSpace ℝ (Fin 4), f ‖x‖ := by
    rw [← (PiLp.volume_preserving_toLp (Fin 4)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).measurableEmbedding]
    simp only [radius_eq_norm]
  have hball : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1) = π ^ 2 / 2 := by
    rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp),
      finrank_euclideanSpace_fin, ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_ofReal (by positivity)]
    norm_num [Nat.factorial]
  rw [h, integral_fun_norm_addHaar volume, finrank_euclideanSpace_fin, hball,
    show (4 : ℕ) - 1 = 3 from rfl, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  push_cast
  ring

/-- `∫ (|y|² + c)^(-4) dy = π²/(6c²)` for `c > 0`. -/
theorem integral_inv_radiusSq_add_pow_four {c : ℝ} (hc : 0 < c) :
    ∫ y : Fin 4 → ℝ, ((radiusSq y + c) ^ 4)⁻¹ = π ^ 2 / (6 * c ^ 2) := by
  have h : ∀ y : Fin 4 → ℝ, ((radiusSq y + c) ^ 4)⁻¹ = ((radius y ^ 2 + c) ^ 4)⁻¹ := fun y => by
    rw [radius_sq]
  simp only [h]
  rw [integral_comp_radius_fin_four fun r => ((r ^ 2 + c) ^ 4)⁻¹]
  have hpos : ∀ r : ℝ, 0 < r ^ 2 + c := fun r => by positivity
  have hd : ∀ r : ℝ, HasDerivAt (fun r => -(3 * r ^ 2 + c) / (12 * (r ^ 2 + c) ^ 3))
      (r ^ 3 * ((r ^ 2 + c) ^ 4)⁻¹) r := by
    intro r
    have h1 : HasDerivAt (fun r : ℝ => r ^ 2 + c) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).add_const c
    have h2 := (((hasDerivAt_pow 2 r).const_mul 3).add_const c).neg
    have h3 := (h1.fun_pow 3).const_mul 12
    have h0 := (hpos r).ne'
    refine (h2.div h3 (by positivity)).congr_deriv ?_
    simp only [Pi.neg_apply]
    push_cast
    field_simp
    ring
  have hlim : Tendsto (fun r : ℝ => -(3 * r ^ 2 + c) / (12 * (r ^ 2 + c) ^ 3)) atTop (𝓝 0) := by
    have hg : Tendsto (fun r : ℝ => r ^ 2 + c) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero)
    have h1 : Tendsto (fun u : ℝ => -(1 / 4) * u⁻¹ ^ 2 + c / 6 * u⁻¹ ^ 3) atTop (𝓝 0) := by
      have := ((tendsto_inv_atTop_zero.pow 2).const_mul (-(1 / 4) : ℝ)).add
        ((tendsto_inv_atTop_zero.pow 3).const_mul (c / 6))
      simpa using this
    refine (h1.comp hg).congr fun r => ?_
    have h0 := (hpos r).ne'
    simp only [Function.comp_apply]
    field_simp
    ring
  have hI := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0) (fun r _ => hd r)
    (fun r (hr : 0 < r) => mul_nonneg (pow_nonneg hr.le 3) (inv_nonneg.2 (by positivity))) hlim
  simp only [smul_eq_mul]
  rw [hI]
  have := hc.ne'
  field_simp
  ring

theorem integrable_inv_radiusSq_add_pow_four {c : ℝ} (hc : 0 < c) :
    Integrable fun y : Fin 4 → ℝ => ((radiusSq y + c) ^ 4)⁻¹ := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_inv_radiusSq_add_pow_four hc]
  have := pi_pos
  positivity

end PhysicsMath.Mathematics
