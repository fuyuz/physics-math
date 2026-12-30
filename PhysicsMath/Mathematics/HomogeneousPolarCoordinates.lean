module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import PhysicsMath.Mathematics.PolarCoordinatesThree
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import PhysicsMath.Mathematics.Radius

/-!
# Integrals of a radial function times a function of the direction in `ℝ³`

In polar coordinates `∫ w(|y|) k(y/|y|) d³y = (∫_{S²} k) ∫₀^∞ r² w(r) dr`, with the surface
measure of the unit sphere. Pure mathematics; no physical assumption is used.

## Main definitions
- `sphereIntegral k`: `∫_{S²} k`

## Main results
- `integrable_radial_mul_direction`, `integral_radial_mul_direction`
-/

@[expose] public section

open MeasureTheory Set Metric

namespace PhysicsMath.Mathematics

/-- The integral of `k` over the unit sphere of three-dimensional space, with the surface
measure. -/
noncomputable def sphereIntegral (k : (Fin 3 → ℝ) → ℝ) : ℝ :=
  ∫ s : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, k (WithLp.ofLp (s : EuclideanSpace ℝ (Fin 3)))
    ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere

private theorem polar (w : ℝ → ℝ) {k : (Fin 3 → ℝ) → ℝ} (hk : Continuous k)
    (hw : IntegrableOn (fun r => r ^ 2 * w r) (Ioi 0)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) =>
        w ‖x‖ * k (‖x‖⁻¹ • WithLp.ofLp x)) ∧
      ∫ x : EuclideanSpace ℝ (Fin 3), w ‖x‖ * k (‖x‖⁻¹ • WithLp.ofLp x)
        = sphereIntegral k * ∫ r in Ioi (0 : ℝ), r ^ 2 * w r := by
  have hwi : Integrable fun x : EuclideanSpace ℝ (Fin 3) => w ‖x‖ := by
    rw [integrable_fun_norm_addHaar volume (f := w), finrank_euclideanSpace_fin]
    exact hw
  have hkc : Continuous fun y : EuclideanSpace ℝ (Fin 3) => k (WithLp.ofLp y) :=
    hk.comp (PiLp.continuous_ofLp 2 _)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3))
    1).exists_bound_of_continuousOn hkc.continuousOn
  have hi : Integrable fun x : EuclideanSpace ℝ (Fin 3) =>
      w ‖x‖ * k (‖x‖⁻¹ • WithLp.ofLp x) := by
    refine hwi.mul_bdd (c := C) ?_ (Filter.Eventually.of_forall fun x => ?_)
    · have : Measurable fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖⁻¹ • x :=
        measurable_norm.inv.smul measurable_id
      exact (hkc.measurable.comp this).aestronglyMeasurable
    · refine hC (‖x‖⁻¹ • x) (mem_closedBall_zero_iff.2 ?_)
      rw [norm_smul, norm_inv, norm_norm]
      exact inv_mul_le_one
  refine ⟨hi, ?_⟩
  have hk' : sphereIntegral k = ∫ n, k n ∂sphereMeasure 3 := by
    have hm : MeasurableEmbedding
        fun n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
          WithLp.ofLp (n : EuclideanSpace ℝ (Fin 3)) := by
        refine Measurable.measurableEmbedding measurable_ofLp_sphere fun a b h => ?_
        exact Subtype.ext (WithLp.ofLp_injective 2 h)
    rw [sphereIntegral, sphereMeasure, hm.integral_map]
  have hae : ∀ᵐ n ∂sphereMeasure 3, ‖WithLp.toLp 2 n‖ = 1 := by
    refine (ae_dotProduct_self_eq_one (d := 3)).mono fun n hn => ?_
    rw [← radius_eq_norm, radius, radiusSq_eq_dotProduct, hn, Real.sqrt_one]
  rw [integral_eq_integral_Ioi_sphereMeasure hi, hk', mul_comm, ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  have h : ∫ n, w ‖r • WithLp.toLp 2 n‖
        * k (‖r • WithLp.toLp 2 n‖⁻¹ • WithLp.ofLp (r • WithLp.toLp 2 n)) ∂sphereMeasure 3
      = w r * ∫ n, k n ∂sphereMeasure 3 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (hae.mono fun n hn => ?_)
    simp only [norm_smul, hn, mul_one, Real.norm_of_nonneg hr.le, WithLp.ofLp_smul,
      inv_smul_smul₀ hr.ne']
  simp only [h, smul_eq_mul]
  ring

private theorem radius_ofLp (x : EuclideanSpace ℝ (Fin 3)) : radius (WithLp.ofLp x) = ‖x‖ := by
  rw [radius_eq_norm, WithLp.toLp_ofLp]

/-- `w(|y|) k(y/|y|)` is integrable over `ℝ³` if `k` is continuous and `r² w(r)` is integrable. -/
theorem integrable_radial_mul_direction {w : ℝ → ℝ} {k : (Fin 3 → ℝ) → ℝ} (hk : Continuous k)
    (hw : IntegrableOn (fun r => r ^ 2 * w r) (Ioi 0)) :
    Integrable fun y : Fin 3 → ℝ => w (radius y) * k ((radius y)⁻¹ • y) := by
  have h := (polar w hk hw).1
  have h2 : Integrable ((fun y : Fin 3 → ℝ => w (radius y) * k ((radius y)⁻¹ • y))
      ∘ WithLp.ofLp (p := 2)) := by
    simpa only [Function.comp_def, radius_ofLp] using h
  exact ((PiLp.volume_preserving_ofLp (Fin 3)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding).1 h2

/-- **Polar coordinates** `∫ w(|y|) k(y/|y|) d³y = (∫_{S²} k) ∫₀^∞ r² w(r) dr`. -/
theorem integral_radial_mul_direction {w : ℝ → ℝ} {k : (Fin 3 → ℝ) → ℝ} (hk : Continuous k)
    (hw : IntegrableOn (fun r => r ^ 2 * w r) (Ioi 0)) :
    ∫ y : Fin 3 → ℝ, w (radius y) * k ((radius y)⁻¹ • y)
      = sphereIntegral k * ∫ r in Ioi (0 : ℝ), r ^ 2 * w r := by
  rw [← (polar w hk hw).2, ← (PiLp.volume_preserving_ofLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding]
  simp only [radius_ofLp]

end PhysicsMath.Mathematics
