module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.Pi
public import PhysicsMath.Mathematics.PolarCoordinatesThree
public import PhysicsMath.Mathematics.Radius

/-!
# The integral of `|A n|⁻³` over the unit sphere

For an invertible linear map `A` of `ℝ³`, `∫_{S²} |A n|⁻³ dn = 4π / |det A|`: both sides give the
integral of `e^{-|A x|²}` over `ℝ³`, once in polar coordinates and once by a linear change of
variables. Pure analysis; no physical assumption is used.

## Main results
- `integral_sphereMeasure_inv_radius_mulVec_pow_three`
- `integral_sphereMeasure_det_div_radius_mulVec_pow_three`: `(det A/2) ∫ |A n|⁻³ = 2π sign det A`
-/

@[expose] public section

open MeasureTheory Set Real Matrix
open scoped Matrix

namespace PhysicsMath.Mathematics

/-- `∫ e^{-|y|²} d³y = π^{3/2}`. -/
private theorem integral_exp_neg_radiusSq :
    ∫ y : Fin 3 → ℝ, exp (-radiusSq y) = √π ^ 3 := by
  have h : ∀ y : Fin 3 → ℝ, exp (-radiusSq y) = ∏ i, exp (-1 * y i ^ 2) := by
    intro y
    rw [← exp_sum, radiusSq, ← Finset.sum_neg_distrib]
    simp only [neg_one_mul]
  simp only [h]
  rw [integral_fintype_prod_volume_eq_pow (fun x : ℝ => exp (-1 * x ^ 2)), integral_gaussian,
    div_one, Fintype.card_fin]

private theorem integral_Ioi_sq_mul_exp_neg_sq {a : ℝ} (ha : 0 < a) :
    ∫ r in Ioi (0 : ℝ), r ^ 2 * exp (-(r * a) ^ 2) = √π / 4 * (a ^ 3)⁻¹ := by
  have h1 : ∫ r in Ioi (0 : ℝ), r ^ 2 * exp (-r ^ 2) = √π / 4 := by
    have h := integral_rpow_mul_exp_neg_rpow (p := 2) (q := 2) two_pos (by norm_num)
    simp only [rpow_two] at h
    rw [h, show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
      Gamma_one_half_eq]
    ring
  have h2 := integral_comp_mul_right_Ioi (fun r : ℝ => r ^ 2 * exp (-r ^ 2)) 0 ha
  rw [zero_mul, h1, smul_eq_mul] at h2
  have h3 : ∫ r in Ioi (0 : ℝ), r ^ 2 * exp (-(r * a) ^ 2)
      = (a ^ 2)⁻¹ * ∫ r in Ioi (0 : ℝ), (r * a) ^ 2 * exp (-(r * a) ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    have := ha.ne'
    field_simp
  rw [h3, h2]
  field_simp

/-- **`∫_{S²} |A n|⁻³ dn = 4π / |det A|`** for an invertible matrix `A`. -/
theorem integral_sphereMeasure_inv_radius_mulVec_pow_three {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.det ≠ 0) :
    ∫ n, (radius (A *ᵥ n) ^ 3)⁻¹ ∂sphereMeasure 3 = 4 * π / |A.det| := by
  set L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := LinearMap.toContinuousLinearMap A.toLin' with hL
  have hLA : ∀ x, L x = A *ᵥ x := fun x => by simp [hL]
  have hdet : L.det = A.det := by
    rw [hL, ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap, Matrix.toLin'_apply',
      Matrix.det_mulVecLin]
  have hinj : Function.Injective fun x => A *ᵥ x :=
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det A).2 hA.isUnit)
  have hsurj : Function.Surjective fun x => A *ᵥ x :=
    mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det A).2 hA.isUnit)
  set F : (Fin 3 → ℝ) → ℝ := fun x => exp (-radiusSq (A *ᵥ x)) with hF
  -- the linear change of variables
  have hchange : ∫ x, F x = √π ^ 3 / |A.det| := by
    have h := integral_image_eq_integral_abs_det_fderiv_smul volume (s := univ) (f := L)
      (f' := fun _ => L) MeasurableSet.univ (fun x _ => L.hasFDerivAt.hasFDerivWithinAt)
      (fun a _ b _ hab => hinj (by simpa [hLA] using hab)) fun y => exp (-radiusSq y)
    have himg : L '' univ = univ := image_univ_of_surjective fun y => by
      simpa only [hLA] using hsurj y
    rw [himg, setIntegral_univ, setIntegral_univ, integral_exp_neg_radiusSq] at h
    simp only [hdet, hLA, smul_eq_mul] at h
    rw [integral_const_mul] at h
    rw [eq_div_iff (abs_ne_zero.2 hA), h, mul_comm]
  -- polar coordinates
  set a : (Fin 3 → ℝ) → ℝ := fun n => radius (A *ᵥ n) with ha
  have hac : Continuous a := continuous_radius.comp L.continuous |>.congr fun x => by
    simp [ha, hLA]
  have hae : ∀ᵐ n ∂sphereMeasure 3, n ⬝ᵥ n = 1 := ae_dotProduct_self_eq_one
  have hSc : IsCompact {n : Fin 3 → ℝ | n ⬝ᵥ n = 1} := isCompact_setOf_dotProduct_self_eq_one
  have hapos : ∀ n ∈ {n : Fin 3 → ℝ | n ⬝ᵥ n = 1}, 0 < a n := by
    intro n hn
    refine radius_pos fun h0 => ?_
    have hn0 : n = 0 := hinj (by simpa using h0)
    rw [hn0] at hn
    simp at hn
  obtain ⟨c, hc, hca⟩ := hSc.exists_forall_le' hac.continuousOn hapos
  have hFi : Integrable F := by
    refine Integrable.of_integral_ne_zero ?_
    rw [hchange]
    exact div_ne_zero (pow_ne_zero 3 (sqrt_pos.2 pi_pos).ne') (abs_ne_zero.2 hA)
  have hFi' : Integrable fun x : EuclideanSpace ℝ (Fin 3) => F (WithLp.ofLp x) :=
    ((PiLp.volume_preserving_ofLp (Fin 3)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding).2 hFi
  have hpolar := integral_eq_integral_Ioi_sphereMeasure hFi'
  have hconv : ∫ x : EuclideanSpace ℝ (Fin 3), F (WithLp.ofLp x) = ∫ x, F x :=
    (PiLp.volume_preserving_ofLp (Fin 3)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding F
  have hF' : ∀ (r : ℝ) n, F (WithLp.ofLp (r • WithLp.toLp 2 n)) = exp (-(r * a n) ^ 2) := by
    intro r n
    simp only [hF, ha, WithLp.ofLp_smul, mulVec_smul, mul_pow, radius_sq]
    congr 2
    simp only [radiusSq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  simp only [hF', smul_eq_mul] at hpolar
  rw [hconv, hchange] at hpolar
  -- exchange of the integrals
  have hbound : Integrable (fun r : ℝ => r ^ 2 * exp (-c ^ 2 * r ^ 2))
      (volume.restrict (Ioi 0)) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_sq (pow_pos hc 2) (s := 2) (by norm_num)
    simpa only [rpow_two, IntegrableOn] using h
  have hprod : Integrable (Function.uncurry fun (r : ℝ) (n : Fin 3 → ℝ) =>
      r ^ 2 * exp (-(r * a n) ^ 2)) ((volume.restrict (Ioi 0)).prod (sphereMeasure 3)) := by
    have hg := hbound.mul_prod (integrable_const (1 : ℝ) (μ := sphereMeasure 3))
    have hm : Continuous (Function.uncurry fun (r : ℝ) (n : Fin 3 → ℝ) =>
        r ^ 2 * exp (-(r * a n) ^ 2)) :=
      (continuous_fst.pow 2).mul (continuous_exp.comp
        (((continuous_fst.mul (hac.comp continuous_snd)).pow 2).neg))
    refine hg.mono' hm.aestronglyMeasurable ?_
    have h2 : ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ))).prod (sphereMeasure 3), p.2 ⬝ᵥ p.2 = 1 :=
      Measure.quasiMeasurePreserving_snd.ae hae
    filter_upwards [h2] with p hp
    simp only [Function.uncurry, mul_one, norm_mul, norm_pow, Real.norm_eq_abs, sq_abs, abs_exp]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (sq_nonneg _)
    have h3 := pow_le_pow_left₀ hc.le (hca p.2 hp) 2
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg p.1)
    linear_combination h4
  have hswap : ∫ r in Ioi (0 : ℝ), r ^ 2 * ∫ n, exp (-(r * a n) ^ 2) ∂sphereMeasure 3
      = ∫ n, √π / 4 * (a n ^ 3)⁻¹ ∂sphereMeasure 3 := by
    simp only [← integral_const_mul (μ := sphereMeasure 3)]
    rw [integral_integral_swap hprod]
    refine integral_congr_ae ?_
    filter_upwards [hae] with n hn
    exact integral_Ioi_sq_mul_exp_neg_sq (hapos n hn)
  rw [hswap, integral_const_mul] at hpolar
  have hs : √π ≠ 0 := (sqrt_pos.2 pi_pos).ne'
  have h4 : √π ^ 3 = π * √π := by rw [pow_succ, sq_sqrt pi_pos.le]
  rw [h4] at hpolar
  have h5 : |A.det| ≠ 0 := abs_ne_zero.2 hA
  change ∫ n, (a n ^ 3)⁻¹ ∂sphereMeasure 3 = _
  rw [eq_div_iff h5]
  rw [div_eq_iff h5] at hpolar
  refine mul_left_cancel₀ hs ?_
  linear_combination (-4) * hpolar

/-- **`(det A / 2) ∫_{S²} |A n|⁻³ dn = 2π sign (det A)`** for an invertible matrix `A`. -/
theorem integral_sphereMeasure_det_div_radius_mulVec_pow_three
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.det ≠ 0) :
    ∫ n, A.det / 2 * (radius (A *ᵥ n) ^ 3)⁻¹ ∂sphereMeasure 3
      = 2 * π * ((SignType.sign A.det : SignType) : ℝ) := by
  rw [integral_const_mul, integral_sphereMeasure_inv_radius_mulVec_pow_three hA]
  have h2 : |A.det| ≠ 0 := abs_ne_zero.2 hA
  conv_lhs => enter [1, 1]; rw [← sign_mul_abs A.det]
  field_simp
  ring

end PhysicsMath.Mathematics
