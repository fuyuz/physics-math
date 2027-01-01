module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.Mathematics.SphereArchimedes
public import PhysicsMath.Mathematics.SphereThree

/-!
# Zonal integrals over the unit sphere of `ℝ³`

Integrals over the sphere of functions that depend on the angle to an axis `a`, times a power of
the component along a second vector `e`. They reduce to integrals over `z = n·a`, by Archimedes'
theorem and the invariance of the surface measure under rotations. Pure mathematics; no physical
assumption is used.

## Main results
- `integrable_sphereMeasure_of_continuous`, `integrable_pi_sphereMeasure`
- `sphereMeasure_three_eq_map`: `dn = dz dφ`, as an equality of measures
- `integral_sphere_zonal`: `∫ f(n·a) dn = 2π ∫ f(z) dz`
- `map_dotProduct_sphereMeasure`: `n·a` is uniformly distributed on `[-1, 1]`
- `integral_sphere_zonal_of_continuousOn`: the same as `integral_sphere_zonal` for `f` with values
  in a normed space that is continuous on `[-1, 1]`
- `integral_sphere_zonal_mul`: `∫ f(n·a) (n·e) dn = (a·e) 2π ∫ f(z) z dz`
- `integral_sphere_zonal_mul_sq`: the same with `(n·e)²`
- `sphereMeasure_three_singleton`: points have no area
-/

@[expose] public section

open Real MeasureTheory Set Matrix Filter
open scoped Real BoundedContinuousFunction

namespace PhysicsMath.Mathematics

/-- A continuous function is integrable over the sphere. -/
theorem integrable_sphereMeasure_of_continuous {G : Type*} [NormedAddCommGroup G] {d : ℕ}
    {F : (Fin d → ℝ) → G} (hF : Continuous F) : Integrable F (sphereMeasure d) := by
  have : Continuous fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
      F (WithLp.ofLp (n : EuclideanSpace ℝ (Fin d))) :=
    hF.comp ((PiLp.continuous_ofLp 2 fun _ : Fin d => ℝ).comp continuous_subtypeVal)
  unfold sphereMeasure
  exact (measurable_ofLp_sphere.measurableEmbedding
    fun x y h => Subtype.ext (WithLp.ofLp_injective 2 h)).integrable_map_iff.2
    (this.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

/-- A continuous function of finitely many unit vectors is integrable. -/
theorem integrable_pi_sphereMeasure {ι G : Type*} [Fintype ι] [NormedAddCommGroup G] {d : ℕ}
    {F : (ι → Fin d → ℝ) → G} (hF : Continuous F) :
    Integrable F (Measure.pi fun _ : ι => sphereMeasure d) := by
  set S : Set (Fin d → ℝ) := (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
    WithLp.ofLp (n : EuclideanSpace ℝ (Fin d))) '' univ with hS
  have hSc : IsCompact S := isCompact_univ.image
    ((PiLp.continuous_ofLp 2 fun _ : Fin d => ℝ).comp continuous_subtypeVal)
  have hae : ∀ᵐ n ∂sphereMeasure d, n ∈ S := by
    refine (ae_map_iff measurable_ofLp_sphere.aemeasurable hSc.measurableSet).2 ?_
    exact ae_of_all _ fun n => ⟨n, mem_univ _, rfl⟩
  have hpi : ∀ᵐ t ∂Measure.pi fun _ : ι => sphereMeasure d, t ∈ univ.pi fun _ => S := by
    have : ∀ i : ι, ∀ᵐ t ∂Measure.pi fun _ : ι => sphereMeasure d, t i ∈ S := fun i =>
      (Measure.tendsto_eval_ae_ae (μ := fun _ : ι => sphereMeasure d) (i := i)).eventually hae
    filter_upwards [eventually_all.2 this] with t ht i _ using ht i
  have h := hF.continuousOn.integrableOn_compact (μ := Measure.pi fun _ : ι => sphereMeasure d)
    (isCompact_univ_pi fun _ : ι => hSc)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hpi] at h

/-- **Archimedes' theorem** as an equality of measures: the surface measure of the unit sphere is
the image of `dφ dz`. -/
theorem sphereMeasure_three_eq_map :
    sphereMeasure 3 = ((volume.restrict (Ioo (-π) π)).prod (volume.restrict (Ioo (-1 : ℝ) 1))).map
      fun p => spherePoint p.2 p.1 := by
  have hm : Measurable fun p : ℝ × ℝ => spherePoint p.2 p.1 :=
    measurable_spherePoint.comp measurable_swap
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF hm, lintegral_prod (fun p => F (spherePoint p.2 p.1))
    (hF.comp hm).aemeasurable, lintegral_sphereMeasure_three hF]

/-- The integral over the sphere in the coordinates height and longitude, for continuous
functions. -/
theorem integral_sphereMeasure_three_eq {F : Space3 → ℝ} (hF : Continuous F) :
    ∫ n, F n ∂sphereMeasure 3 = ∫ z in (-1 : ℝ)..1, ∫ φ in (-π)..π, F (spherePoint z φ) := by
  have hm : Measurable fun p : ℝ × ℝ => spherePoint p.2 p.1 :=
    measurable_spherePoint.comp measurable_swap
  have hi := integrable_sphereMeasure_of_continuous (d := 3) hF
  rw [sphereMeasure_three_eq_map] at hi ⊢
  have hi' := (integrable_map_measure hF.aestronglyMeasurable hm.aemeasurable).1 hi
  rw [integral_map hm.aemeasurable hF.aestronglyMeasurable,
    integral_prod_symm (fun p => F (spherePoint p.2 p.1)) hi',
    intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [intervalIntegral.integral_of_le (by linarith [pi_pos]), integral_Ioc_eq_integral_Ioo]

/-- Rotating the axis to the third coordinate direction. -/
private theorem integral_sphere_rotate {a e : Space3} (ha : a ⬝ᵥ a = 1) {F : ℝ → ℝ → ℝ}
    (hF : Continuous fun p : ℝ × ℝ => F p.1 p.2) :
    ∃ c : Space3, c 2 = a ⬝ᵥ e ∧ c 0 ^ 2 + c 1 ^ 2 = e ⬝ᵥ e - (a ⬝ᵥ e) ^ 2 ∧
      ∫ n, F (n ⬝ᵥ a) (n ⬝ᵥ e) ∂sphereMeasure 3
        = ∫ z in (-1 : ℝ)..1, ∫ φ in (-π)..π,
          F z (√(1 - z ^ 2) * (c 0 * cos φ + c 1 * sin φ) + c 2 * z) := by
  obtain ⟨L, hL⟩ := exists_isometryMap_eq_axis a
  have hr : radius a = 1 := by rw [radius, radiusSq_eq_dotProduct_self, ha, sqrt_one]
  rw [hr] at hL
  set c := isometryMap L e with hc
  have hc2 : c 2 = a ⬝ᵥ e := by
    rw [← dotProduct_isometryMap L a e, hL, ← hc]
    simp [dotProduct, Fin.sum_univ_three]
  have hcc : c ⬝ᵥ c = e ⬝ᵥ e := dotProduct_isometryMap L e e
  simp only [dotProduct, Fin.sum_univ_three] at hcc
  refine ⟨c, hc2, ?_, ?_⟩
  · rw [← hc2]
    simp only [dotProduct, Fin.sum_univ_three]
    linear_combination hcc
  have hG : Continuous fun m : Space3 => F (m 2) (m ⬝ᵥ c) :=
    hF.comp ((continuous_apply 2).prodMk (continuous_id.dotProduct continuous_const))
  have h1 : ∫ n, F (n ⬝ᵥ a) (n ⬝ᵥ e) ∂sphereMeasure 3 = ∫ m, F (m 2) (m ⬝ᵥ c) ∂sphereMeasure 3 := by
    have hmp := measurePreserving_isometryMap_sphereMeasure L
    conv_rhs => rw [← hmp.map_eq,
      integral_map hmp.measurable.aemeasurable hG.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun n => ?_)
    have h2 : isometryMap L n 2 = n ⬝ᵥ a := by
      rw [← dotProduct_isometryMap L n a, hL]
      simp [dotProduct, Fin.sum_univ_three]
    simp only [h2, hc, dotProduct_isometryMap]
  rw [h1, integral_sphereMeasure_three_eq hG]
  refine intervalIntegral.integral_congr fun z _ => ?_
  refine intervalIntegral.integral_congr fun φ _ => ?_
  simp only [spherePoint, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  congr 1
  ring

/-- **Zonal integral**: `∫ f(n·a) dn = 2π ∫_{-1}^{1} f(z) dz` for a unit vector `a`. -/
theorem integral_sphere_zonal {a : Space3} (ha : a ⬝ᵥ a = 1) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ n, f (n ⬝ᵥ a) ∂sphereMeasure 3 = 2 * π * ∫ z in (-1 : ℝ)..1, f z := by
  obtain ⟨c, -, -, h⟩ := integral_sphere_rotate (e := a) ha (F := fun x _ => f x)
    (hf.comp continuous_fst)
  rw [h, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun z _ => ?_
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- **Archimedes**: for a unit vector `a`, the component `n · a` of a uniformly distributed
direction is uniformly distributed on `[-1, 1]`. -/
theorem map_dotProduct_sphereMeasure {a : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1) :
    (sphereMeasure 3).map (fun n => n ⬝ᵥ a)
      = ENNReal.ofReal (2 * π) • volume.restrict (Ioc (-1 : ℝ) 1) := by
  have hm : Measurable fun n : Fin 3 → ℝ => n ⬝ᵥ a := by
    unfold dotProduct
    fun_prop
  have : IsFiniteMeasure (sphereMeasure 3) :=
    ⟨by rw [sphereMeasure_three_univ]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure (ENNReal.ofReal (2 * π) • volume.restrict (Ioc (-1 : ℝ) 1)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map hm.aemeasurable f.continuous.aestronglyMeasurable,
    integral_sphere_zonal ha f.continuous, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), intervalIntegral.integral_of_le (by norm_num),
    smul_eq_mul]

/-- **Zonal integral** for functions with values in a normed space that are continuous on
`[-1, 1]`: `∫ g(n·a) dn = 2π ∫_{-1}^{1} g(z) dz`. -/
theorem integral_sphere_zonal_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a : Space3} (ha : a ⬝ᵥ a = 1) {g : ℝ → E}
    (hg : ContinuousOn g (Icc (-1) 1)) :
    ∫ n, g (n ⬝ᵥ a) ∂sphereMeasure 3 = (2 * π) • ∫ z in (-1 : ℝ)..1, g z := by
  have hm : Measurable fun n : Space3 => n ⬝ᵥ a := by
    unfold dotProduct
    fun_prop
  have hgm : AEStronglyMeasurable g ((sphereMeasure 3).map fun n => n ⬝ᵥ a) := by
    rw [map_dotProduct_sphereMeasure ha]
    exact ((hg.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).smul_measure _
  rw [← integral_map hm.aemeasurable hgm, map_dotProduct_sphereMeasure ha, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), intervalIntegral.integral_of_le (by norm_num)]

private theorem integral_neg_pi_pi_linear (p q r : ℝ) :
    ∫ φ in (-π)..π, (p * cos φ + q * sin φ + r) = 2 * π * r := by
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_cos,
    integral_sin, intervalIntegral.integral_const]
  · simp only [sin_neg, sin_pi, cos_neg, smul_eq_mul]
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

private theorem integral_neg_pi_pi_sq (p q r : ℝ) :
    ∫ φ in (-π)..π, (p * cos φ + q * sin φ + r) ^ 2 = π * (p ^ 2 + q ^ 2) + 2 * π * r ^ 2 := by
  have h : ∀ φ : ℝ, (p * cos φ + q * sin φ + r) ^ 2
      = p ^ 2 * cos φ ^ 2 + q ^ 2 * sin φ ^ 2 + 2 * p * q * (sin φ * cos φ)
        + (2 * p * r * cos φ + 2 * q * r * sin φ + r ^ 2) := fun φ => by ring
  simp only [h]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_neg_pi_pi_linear, integral_cos_sq,
    integral_sin_sq, integral_sin_mul_cos₁]
  · simp only [sin_neg, sin_pi, cos_neg, cos_pi]
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- `∫ f(n·a) (n·e) dn = (a·e) 2π ∫_{-1}^{1} f(z) z dz` for a unit vector `a`. -/
theorem integral_sphere_zonal_mul {a : Space3} (ha : a ⬝ᵥ a = 1) (e : Space3) {f : ℝ → ℝ}
    (hf : Continuous f) :
    ∫ n, f (n ⬝ᵥ a) * (n ⬝ᵥ e) ∂sphereMeasure 3
      = (a ⬝ᵥ e) * (2 * π * ∫ z in (-1 : ℝ)..1, f z * z) := by
  obtain ⟨c, hc2, -, h⟩ := integral_sphere_rotate (e := e) ha (F := fun x y => f x * y)
    ((hf.comp continuous_fst).mul continuous_snd)
  rw [h, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun z _ => ?_
  have h1 : (fun φ => √(1 - z ^ 2) * (c 0 * cos φ + c 1 * sin φ) + c 2 * z)
      = fun φ => √(1 - z ^ 2) * c 0 * cos φ + √(1 - z ^ 2) * c 1 * sin φ + c 2 * z :=
    funext fun φ => by ring
  rw [intervalIntegral.integral_const_mul, h1, integral_neg_pi_pi_linear, hc2]
  ring

/-- `∫ f(n·a) (n·e)² dn = 2π ∫_{-1}^{1} f(z) ((a·e)² z² + (e·e - (a·e)²) (1 - z²)/2) dz` for a
unit vector `a`. -/
theorem integral_sphere_zonal_mul_sq {a : Space3} (ha : a ⬝ᵥ a = 1) (e : Space3) {f : ℝ → ℝ}
    (hf : Continuous f) :
    ∫ n, f (n ⬝ᵥ a) * (n ⬝ᵥ e) ^ 2 ∂sphereMeasure 3
      = 2 * π * ∫ z in (-1 : ℝ)..1,
        f z * ((a ⬝ᵥ e) ^ 2 * z ^ 2 + (e ⬝ᵥ e - (a ⬝ᵥ e) ^ 2) * ((1 - z ^ 2) / 2)) := by
  obtain ⟨c, hc2, hc01, h⟩ := integral_sphere_rotate (e := e) ha (F := fun x y => f x * y ^ 2)
    ((hf.comp continuous_fst).mul (continuous_snd.pow 2))
  rw [h, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun z hz => ?_
  rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz
  have hs : √(1 - z ^ 2) ^ 2 = 1 - z ^ 2 := sq_sqrt (by nlinarith [hz.1, hz.2])
  have h1 : (fun φ => (√(1 - z ^ 2) * (c 0 * cos φ + c 1 * sin φ) + c 2 * z) ^ 2)
      = fun φ => (√(1 - z ^ 2) * c 0 * cos φ + √(1 - z ^ 2) * c 1 * sin φ + c 2 * z) ^ 2 :=
    funext fun φ => by ring
  rw [intervalIntegral.integral_const_mul, h1, integral_neg_pi_pi_sq, ← hc01, ← hc2, mul_pow,
    mul_pow, hs]
  ring

/-- Points of the sphere have no area. -/
theorem sphereMeasure_three_singleton (v : Space3) : sphereMeasure 3 {v} = 0 := by
  have hm : Measurable fun p : ℝ × ℝ => spherePoint p.2 p.1 :=
    measurable_spherePoint.comp measurable_swap
  rw [sphereMeasure_three_eq_map, Measure.map_apply hm (measurableSet_singleton v)]
  refine measure_mono_null (t := univ ×ˢ {v 2}) (fun p hp => ⟨mem_univ _, ?_⟩) ?_
  · exact congrFun (show spherePoint p.2 p.1 = v from hp) 2
  · rw [Measure.prod_prod,
      show volume.restrict (Ioo (-1 : ℝ) 1) {v 2} = 0 from
        measure_singleton (μ := volume.restrict (Ioo (-1 : ℝ) 1)) (v 2), mul_zero]

end PhysicsMath.Mathematics
