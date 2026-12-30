module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import PhysicsMath.Mathematics.Radius
public import PhysicsMath.Mathematics.SphereMoments
public import PhysicsMath.Mathematics.SphereZonal

/-!
# The integral of `1/|x - R n|` over the unit sphere

`∫ dn/|x - R n| = 4π / max(|x|, R)`: outside the sphere of radius `R` it is that of the centre,
inside it is constant. This holds on the sphere itself as well.

## Main results
- `map_dotProduct_sphereMeasure`: `n · a` is uniformly distributed on `[-1, 1]`
- `integral_inv_radius_sub_sphere`
-/

@[expose] public section

open MeasureTheory Set Matrix
open scoped Real BoundedContinuousFunction

namespace PhysicsMath.Mathematics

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

private theorem integrableOn_and_integral_inv_sqrt {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    IntegrableOn (fun z => (√(r ^ 2 + R ^ 2 - 2 * r * R * z))⁻¹) (Ioc (-1) 1) ∧
      ∫ z in (-1 : ℝ)..1, (√(r ^ 2 + R ^ 2 - 2 * r * R * z))⁻¹ = 2 / max r R := by
  set F : ℝ → ℝ := fun z => -√(r ^ 2 + R ^ 2 - 2 * r * R * z) / (r * R) with hF
  have hFc : ContinuousOn F (Icc (-1) 1) := Continuous.continuousOn (by fun_prop)
  have hpos : ∀ z ∈ Ioo (-1 : ℝ) 1, 0 < r ^ 2 + R ^ 2 - 2 * r * R * z := by
    intro z hz
    have h1 : 0 < 2 * r * R * (1 - z) := mul_pos (by positivity) (sub_pos.2 hz.2)
    linarith [sq_nonneg (r - R)]
  have hd : ∀ z ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt F (√(r ^ 2 + R ^ 2 - 2 * r * R * z))⁻¹ z := by
    intro z hz
    have h1 : HasDerivAt (fun z => r ^ 2 + R ^ 2 - 2 * r * R * z) (-(2 * r * R)) z := by
      simpa using ((hasDerivAt_id z).const_mul (2 * r * R)).const_sub (r ^ 2 + R ^ 2)
    refine ((h1.sqrt (hpos z hz).ne').neg.div_const (r * R)).congr_deriv ?_
    have := (Real.sqrt_pos.2 (hpos z hz)).ne'
    have := hr.ne'
    have := hR.ne'
    field_simp
  have hi : IntegrableOn (fun z => (√(r ^ 2 + R ^ 2 - 2 * r * R * z))⁻¹) (Ioc (-1) 1) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hFc hd fun _ _ =>
      inv_nonneg.2 (Real.sqrt_nonneg _)
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hFc hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2 hi)]
  have h1 : √(r ^ 2 + R ^ 2 - 2 * r * R * 1) = |r - R| := by
    rw [← Real.sqrt_sq_eq_abs]
    congr 1
    ring
  have h2 : √(r ^ 2 + R ^ 2 - 2 * r * R * -1) = r + R := by
    rw [← Real.sqrt_sq (add_pos hr hR).le]
    congr 1
    ring
  have hr0 := hr.ne'
  have hR0 := hR.ne'
  simp only [hF, h1, h2]
  rcases le_total r R with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]
    field_simp
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]
    field_simp
    ring

private theorem ae_dotProduct_self : ∀ᵐ n ∂sphereMeasure 3, n ⬝ᵥ n = 1 := by
  have hm : MeasurableSet {n : Fin 3 → ℝ | n ⬝ᵥ n = 1} := by
    refine (isClosed_eq ?_ continuous_const).measurableSet
    unfold dotProduct
    fun_prop
  rw [sphereMeasure, ae_map_iff measurable_ofLp_sphere.aemeasurable hm]
  refine ae_of_all _ fun n => ?_
  have h := EuclideanSpace.real_norm_sq_eq (n : EuclideanSpace ℝ (Fin 3))
  rw [norm_eq_of_mem_sphere n, one_pow] at h
  simp only [dotProduct, ← sq]
  exact h.symm

/-- **Newton's shell theorem**: `∫ dn/|x - R n| = 4π / max(|x|, R)`. -/
theorem integral_inv_radius_sub_sphere {R : ℝ} (hR : 0 < R) (x : Fin 3 → ℝ) :
    Integrable (fun n => (radius (x - R • n))⁻¹) (sphereMeasure 3) ∧
      ∫ n, (radius (x - R • n))⁻¹ ∂sphereMeasure 3 = 4 * π / max (radius x) R := by
  have : IsFiniteMeasure (sphereMeasure 3) :=
    ⟨by rw [sphereMeasure_three_univ]; exact ENNReal.ofReal_lt_top⟩
  have hsq : ∀ n : Fin 3 → ℝ, n ⬝ᵥ n = 1 →
      radiusSq (x - R • n) = radius x ^ 2 + R ^ 2 - 2 * R * (n ⬝ᵥ x) := by
    intro n hn
    rw [radius_sq]
    simp only [dotProduct, Fin.sum_univ_three] at hn
    simp only [radiusSq, dotProduct, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    linear_combination R ^ 2 * hn
  rcases eq_or_ne x 0 with rfl | hx
  · have h0 : radius (0 : Fin 3 → ℝ) = 0 := radius_eq_zero.2 rfl
    have e : (fun n => (radius (0 - R • n))⁻¹) =ᵐ[sphereMeasure 3] fun _ => R⁻¹ := by
      filter_upwards [ae_dotProduct_self] with n hn
      rw [radius, hsq n hn, h0, dotProduct_zero, zero_pow two_ne_zero, zero_add, mul_zero,
        sub_zero, Real.sqrt_sq hR.le]
    refine ⟨(integrable_const _).congr e.symm, ?_⟩
    rw [integral_congr_ae e, integral_const, sphereMeasure_three_real_univ, h0,
      max_eq_right hR.le, smul_eq_mul, div_eq_mul_inv]
  · have hr := radius_pos hx
    set a : Fin 3 → ℝ := (radius x)⁻¹ • x with ha
    have haa : a ⬝ᵥ a = 1 := by
      have h1 : x ⬝ᵥ x = radius x ^ 2 := by
        rw [radius_sq]
        simp only [dotProduct, radiusSq, sq]
      rw [ha, smul_dotProduct, dotProduct_smul, h1, smul_eq_mul, smul_eq_mul]
      field_simp
    set g : ℝ → ℝ := fun z => (√(radius x ^ 2 + R ^ 2 - 2 * radius x * R * z))⁻¹ with hg
    have hgm : Measurable g := by
      rw [hg]
      fun_prop
    have hm : Measurable fun n : Fin 3 → ℝ => n ⬝ᵥ a := by
      unfold dotProduct
      fun_prop
    have e : (fun n => (radius (x - R • n))⁻¹) =ᵐ[sphereMeasure 3] fun n => g (n ⬝ᵥ a) := by
      filter_upwards [ae_dotProduct_self] with n hn
      have h1 : radius x * (n ⬝ᵥ a) = n ⬝ᵥ x := by
        rw [ha, dotProduct_smul, smul_eq_mul, mul_inv_cancel_left₀ hr.ne']
      simp only [hg]
      rw [radius, hsq n hn, ← h1]
      congr 2
      ring
    obtain ⟨hi, hv⟩ := integrableOn_and_integral_inv_sqrt hr hR
    have hmap := map_dotProduct_sphereMeasure haa
    have hig : Integrable g ((sphereMeasure 3).map fun n => n ⬝ᵥ a) := by
      rw [hmap]
      exact Integrable.smul_measure hi ENNReal.ofReal_ne_top
    refine ⟨(hig.comp_measurable hm).congr e.symm, ?_⟩
    rw [integral_congr_ae e, ← integral_map hm.aemeasurable hgm.aestronglyMeasurable, hmap,
      integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
      ← intervalIntegral.integral_of_le (by norm_num), hg, hv, smul_eq_mul]
    ring

end PhysicsMath.Mathematics
