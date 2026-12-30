module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Prod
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
  set μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))) with hμ
  set ν := Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1) with hν
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 = 2 := by
    rw [finrank_euclideanSpace_fin]
  set g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
    fun s => k (WithLp.ofLp (s : EuclideanSpace ℝ (Fin 3))) with hg
  set h : Ioi (0 : ℝ) → ℝ := fun r => w r with hh
  have hgc : Continuous g := hk.comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtypeVal)
  have hgi : Integrable g μ.toSphere :=
    hgc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdens : Measurable fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ 2) := by fun_prop
  have hfin : ∀ᵐ r : Ioi (0 : ℝ) ∂(Measure.comap Subtype.val volume),
      ENNReal.ofReal (r.1 ^ 2) < ⊤ := Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have htoReal : ∀ r : Ioi (0 : ℝ), (ENNReal.ofReal (r.1 ^ 2)).toReal • h r
      = (fun r : ℝ => r ^ 2 * w r) r := fun r => by
    rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
  have hhi : Integrable h ν := by
    rw [hν, hdim, Measure.volumeIoiPow, integrable_withDensity_iff_integrable_smul' hdens hfin]
    simp only [htoReal]
    exact (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).1 hw
  have hhv : ∫ r, h r ∂ν = ∫ r in Ioi (0 : ℝ), r ^ 2 * w r := by
    rw [hν, hdim, Measure.volumeIoiPow,
      integral_withDensity_eq_integral_toReal_smul hdens hfin]
    simp only [htoReal]
    exact integral_subtype_comap measurableSet_Ioi (fun r => r ^ 2 * w r)
  set f : ({(0)}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) → ℝ :=
    fun x => w ‖x.val‖ * k (‖x.val‖⁻¹ • WithLp.ofLp x.val) with hf
  have hcomp : (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Ioi (0 : ℝ) => g p.1 * h p.2)
      ∘ homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3)) = f := by
    funext x
    simp [hg, hh, hf, mul_comm]
  have hmp := μ.measurePreserving_homeomorphUnitSphereProd
  have hemb := (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3))).measurableEmbedding
  have hfi : Integrable f (μ.comap (↑)) := by
    rw [← hcomp]
    exact (hmp.integrable_comp_emb hemb).2 (hgi.mul_prod hhi)
  have hfv : ∫ x, f x ∂(μ.comap (↑)) = sphereIntegral k * ∫ r in Ioi (0 : ℝ), r ^ 2 * w r := by
    rw [← hcomp]
    refine (hmp.integral_comp hemb (fun p => g p.1 * h p.2)).trans ?_
    rw [integral_prod_mul, ← hν, hhv]
    rfl
  have hr : (μ.restrict {(0)}ᶜ) = μ := restrict_compl_singleton 0
  constructor
  · have h1 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) =>
        w ‖x‖ * k (‖x‖⁻¹ • WithLp.ofLp x)) {(0)}ᶜ μ :=
      (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).2 hfi
    rwa [IntegrableOn, hr] at h1
  · rw [← hfv]
    exact ((integral_subtype_comap (measurableSet_singleton _).compl
      (fun x : EuclideanSpace ℝ (Fin 3) => w ‖x‖ * k (‖x‖⁻¹ • WithLp.ofLp x))).trans
      (by rw [hr])).symm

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
