module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import PhysicsMath.Mathematics.SphereMeasure

/-!
# Polar coordinates in `ℝ³`

`∫ F d³x = ∫₀^∞ r² (∫ F(rn) dn) dr` for integrable functions with values in a normed space. The
version for functions with values in `[0, ∞]` is in `SphereArchimedes.lean`. Pure mathematics; no
physical assumption is used.

## Main results
- `integral_eq_integral_Ioi_sphereMeasure`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open MeasureTheory Set Filter Metric

local notation "E₃" => EuclideanSpace ℝ (Fin 3)

/-- **Polar coordinates** in `ℝ³`: `d³x = r² dr dn`. -/
theorem integral_eq_integral_Ioi_sphereMeasure {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : EuclideanSpace ℝ (Fin 3) → G} (hF : Integrable F) :
    ∫ x, F x = ∫ r in Ioi (0 : ℝ), r ^ 2 • ∫ n, F (r • WithLp.toLp 2 n) ∂sphereMeasure 3 := by
  have hdim : Module.finrank ℝ E₃ - 1 = 2 := by simp
  have h0 : ∫ x, F x = ∫ x : ({0}ᶜ : Set E₃), F x ∂(volume.comap Subtype.val) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
  have hmp := (volume : Measure E₃).measurePreserving_homeomorphUnitSphereProd
  rw [hdim] at hmp
  set H : sphere (0 : E₃) 1 × Ioi (0 : ℝ) → G := fun p => F ((p.2 : ℝ) • (p.1 : E₃)) with hH
  have hHh : ∀ x : ({0}ᶜ : Set E₃), H (homeomorphUnitSphereProd E₃ x) = F x := fun x => by
    have hx : ‖(x : E₃)‖ ≠ 0 := norm_ne_zero_iff.2 x.2
    simp [hH, smul_smul, hx]
  have hemb := (homeomorphUnitSphereProd E₃).measurableEmbedding
  have h1 : ∫ x, F x = ∫ p, H p
      ∂((volume : Measure E₃).toSphere.prod (Measure.volumeIoiPow 2)) := by
    rw [h0, ← hmp.integral_comp hemb]
    exact integral_congr_ae (Eventually.of_forall fun x => (hHh x).symm)
  have hHi : Integrable H ((volume : Measure E₃).toSphere.prod (Measure.volumeIoiPow 2)) := by
    rw [← hmp.integrable_comp_emb hemb]
    have : Integrable (fun x : ({0}ᶜ : Set E₃) => F x) (volume.comap Subtype.val) := by
      have h := hF.integrableOn (s := ({0}ᶜ : Set E₃))
      rw [integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl] at h
      exact h
    exact this.congr (Eventually.of_forall fun x => (hHh x).symm)
  rw [h1, integral_prod_symm _ hHi, Measure.volumeIoiPow,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_subtype_comap measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  have hr : (0 : ℝ) ≤ r.1 := le_of_lt r.2
  have hs : ∫ n, F (r.1 • WithLp.toLp 2 n) ∂sphereMeasure 3
      = ∫ n : sphere (0 : E₃) 1, H (n, r) ∂(volume : Measure E₃).toSphere := by
    have hm : MeasurableEmbedding fun n : sphere (0 : E₃) 1 => WithLp.ofLp (n : E₃) := by
      refine Measurable.measurableEmbedding measurable_ofLp_sphere fun a b h => ?_
      exact Subtype.ext (WithLp.ofLp_injective 2 h)
    rw [sphereMeasure, hm.integral_map]
  simp only [ENNReal.toReal_ofReal (pow_nonneg hr 2), hs]

end PhysicsMath.Mathematics
