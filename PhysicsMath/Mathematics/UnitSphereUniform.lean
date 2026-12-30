module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import PhysicsMath.Mathematics.SphereMeasure

/-!
# The uniform measure of the unit sphere as a measure on the space

Mathlib's surface measure `Measure.toSphere` lives on the unit sphere. Here it is moved to the
surrounding Euclidean space, as a finite measure concentrated on `‖v‖ = 1` that every orthogonal
map preserves. In one dimension it sits on the two points `±1`. Pure mathematics; no physical
assumption is used.

## Main definitions
- `unitSphereMeasure n`: the surface measure of the unit sphere of `ℝⁿ`

## Main results
- `ae_norm_unitSphereMeasure`: it is concentrated on the unit sphere
- `unitSphereMeasure_ne_zero`: it is not zero for `n ≥ 1`
- `measurePreserving_unitSphereMeasure`: orthogonal maps preserve it
-/

@[expose] public section

open MeasureTheory Set Metric
open scoped Pointwise

namespace PhysicsMath.Mathematics

variable (n : ℕ)

/-- The surface measure of the unit sphere, as a measure on `ℝⁿ`. -/
noncomputable def unitSphereMeasure : Measure (EuclideanSpace ℝ (Fin n)) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere).map (↑)

instance : IsFiniteMeasure (unitSphereMeasure n) := by
  unfold unitSphereMeasure; infer_instance

/-- It is concentrated on the unit sphere. -/
theorem ae_norm_unitSphereMeasure : ∀ᵐ v ∂unitSphereMeasure n, ‖v‖ = 1 :=
  (ae_map_iff measurable_subtypeVal.aemeasurable
    (isClosed_eq continuous_norm continuous_const).measurableSet).2
    (.of_forall fun v => norm_eq_of_mem_sphere v)

/-- It is not the zero measure. -/
theorem unitSphereMeasure_ne_zero [NeZero n] : unitSphereMeasure n ≠ 0 := by
  rw [unitSphereMeasure, Ne, Measure.map_eq_zero_iff measurable_subtypeVal.aemeasurable,
    Measure.toSphere_eq_zero_iff_finrank, finrank_euclideanSpace_fin]
  exact NeZero.ne n

/-- **Orthogonal maps preserve the surface measure.** -/
theorem measurePreserving_unitSphereMeasure
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    MeasurePreserving R (unitSphereMeasure n) (unitSphereMeasure n) := by
  refine ⟨R.continuous.measurable, Measure.ext fun s hs => ?_⟩
  have hsR : MeasurableSet (R ⁻¹' s) := R.continuous.measurable hs
  rw [Measure.map_apply R.continuous.measurable hs, unitSphereMeasure,
    Measure.map_apply measurable_subtypeVal hsR, Measure.map_apply measurable_subtypeVal hs,
    Measure.toSphere_apply' _ (measurable_subtypeVal hsR),
    Measure.toSphere_apply' _ (measurable_subtypeVal hs)]
  -- the cone over the preimage is the preimage of the cone
  have hcone : Ioo (0 : ℝ) 1 • ((↑) '' ((↑) ⁻¹' (R ⁻¹' s) :
        Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) : Set (EuclideanSpace ℝ (Fin n)))
      = R ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' ((↑) ⁻¹' s :
        Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) : Set (EuclideanSpace ℝ (Fin n)))) := by
    simp only [Subtype.image_preimage_coe]
    ext x
    simp only [mem_preimage, mem_smul, mem_inter_iff, mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨r, hr, y, ⟨hy1, hy2⟩, rfl⟩
      exact ⟨r, hr, R y, ⟨by rwa [R.norm_map], hy2⟩, (map_smul R r y).symm⟩
    · rintro ⟨r, hr, y, ⟨hy1, hy2⟩, h⟩
      refine ⟨r, hr, R.symm y, ⟨by rwa [R.symm.norm_map], by rwa [R.apply_symm_apply]⟩, ?_⟩
      rw [← map_smul, h, R.symm_apply_apply]
  rw [hcone, R.measurePreserving.measure_preimage_emb R.toHomeomorph.measurableEmbedding]

/-- The surface measure of `SphereMeasure.lean`, on `ℝⁿ` as functions, is the image of this
one. -/
theorem sphereMeasure_eq_map_unitSphereMeasure :
    sphereMeasure n = (unitSphereMeasure n).map WithLp.ofLp := by
  rw [unitSphereMeasure, Measure.map_map (WithLp.measurable_ofLp 2 _) measurable_subtypeVal]
  rfl

end PhysicsMath.Mathematics
