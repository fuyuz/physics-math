module

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import PhysicsMath.Mathematics.SphereMeasure

/-!
# Polar coordinates and Archimedes' theorem

The surface measure of the unit sphere of three-dimensional space is `dz dφ`. Pure mathematics; no
physical assumption is used.

## Main results
- `lintegral_eq_lintegral_sphereMeasure`: polar coordinates
- `lintegral_sphereMeasure_three`: `∫ F dn = ∫_{-π}^{π} ∫_{-1}^{1} F(√(1-z²) cos φ,
  √(1-z²) sin φ, z) dz dφ`
-/

@[expose] public section

open MeasureTheory Set Metric Real
open scoped ENNReal Pointwise

namespace PhysicsMath.Mathematics

/-- Three-dimensional space in Cartesian components. -/
abbrev Space3 := Fin 3 → ℝ

/-- The reflection `w - 2 (w·n) n` of the vector `w` in the plane with the unit normal `n`. -/
def reflect (n w : Space3) : Space3 :=
  w - (2 * (w ⬝ᵥ n)) • n

theorem continuous_reflect : Continuous fun p : Space3 × Space3 => reflect p.1 p.2 := by
  unfold reflect dotProduct
  fun_prop

theorem measurable_reflect : Measurable fun p : Space3 × Space3 => reflect p.1 p.2 :=
  continuous_reflect.measurable

theorem radiusSq_eq_dotProduct_self (x : Space3) : radiusSq x = x ⬝ᵥ x := by
  simp [radiusSq, dotProduct, sq]

theorem radiusSq_reflect {n : Space3} (hn : n ⬝ᵥ n = 1) (w : Space3) :
    radiusSq (reflect n w) = radiusSq w := by
  simp only [radiusSq_eq_dotProduct_self, reflect, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hn, dotProduct_comm n w]
  ring

theorem radius_reflect {n : Space3} (hn : n ⬝ᵥ n = 1) (w : Space3) :
    radius (reflect n w) = radius w := by
  rw [radius, radius, radiusSq_reflect hn]

/-- The reflection reverses the normal component. -/
theorem reflect_dotProduct {n : Space3} (hn : n ⬝ᵥ n = 1) (w : Space3) :
    reflect n w ⬝ᵥ n = -(w ⬝ᵥ n) := by
  simp only [reflect, sub_dotProduct, smul_dotProduct, smul_eq_mul, hn]
  ring

theorem reflect_ne_zero {n w : Space3} (hn : n ⬝ᵥ n = 1) (hw : w ≠ 0) : reflect n w ≠ 0 := by
  intro h
  have := radius_reflect hn w
  rw [h, radius_zero] at this
  exact hw (radius_eq_zero.1 this.symm)

/-! ## Polar coordinates -/

theorem measurePreserving_ofLp_three :
    MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin 3) → Space3) volume volume :=
  PiLp.volume_preserving_ofLp (Fin 3)

/-- **Polar coordinates**: `dz = r² dr dn`. -/
theorem lintegral_eq_lintegral_sphereMeasure {f : Space3 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z = ∫⁻ n, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * f (r • n)
      ∂volume ∂sphereMeasure 3 := by
  set E := EuclideanSpace ℝ (Fin 3)
  set g : E → ℝ≥0∞ := fun x => f (WithLp.ofLp x) with hg
  have hgm : Measurable g := hf.comp measurePreserving_ofLp_three.measurable
  have h1 : ∫⁻ z, f z = ∫⁻ x, g x := (measurePreserving_ofLp_three.lintegral_comp hf).symm
  have h2 : ∫⁻ x, g x = ∫⁻ x : ({0}ᶜ : Set E), g x ∂(volume : Measure E).comap (↑) := by
    rw [lintegral_subtype_comap (measurableSet_singleton 0).compl, restrict_compl_singleton]
  have hmp := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  have hdim : Module.finrank ℝ E - 1 = 2 := by simp [E]
  rw [hdim] at hmp
  have h3 : ∫⁻ x : ({0}ᶜ : Set E), g x ∂(volume : Measure E).comap (↑)
      = ∫⁻ p : sphere (0 : E) 1 × Ioi (0 : ℝ), g ((p.2 : ℝ) • (p.1 : E))
        ∂(volume : Measure E).toSphere.prod (Measure.volumeIoiPow 2) := by
    rw [← hmp.lintegral_comp (by fun_prop)]
    refine lintegral_congr fun x => ?_
    congr 1
    have := (homeomorphUnitSphereProd E).symm_apply_apply x
    conv_lhs => rw [← this]
    rfl
  rw [h1, h2, h3, lintegral_prod _ (by fun_prop)]
  rw [sphereMeasure, lintegral_map (by
    have : Measurable fun p : Space3 × ℝ => ENNReal.ofReal (p.2 ^ 2) * f (p.2 • p.1) := by
      fun_prop
    exact this.lintegral_prod_right') measurable_ofLp_sphere]
  refine lintegral_congr fun n => ?_
  unfold Measure.volumeIoiPow
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  rw [← lintegral_subtype_comap measurableSet_Ioi]
  rfl

/-! ## Archimedes' theorem -/

/-- The point of the unit sphere with the height `z` and the longitude `φ`. -/
noncomputable def spherePoint (z φ : ℝ) : Space3 :=
  ![√(1 - z ^ 2) * cos φ, √(1 - z ^ 2) * sin φ, z]

theorem measurable_spherePoint : Measurable fun p : ℝ × ℝ => spherePoint p.1 p.2 := by
  refine measurable_pi_iff.2 fun i => ?_
  fin_cases i <;> simp [spherePoint] <;> fun_prop

theorem measurable_vec3 : Measurable fun p : ℝ × ℝ × ℝ => (![p.1, p.2.1, p.2.2] : Space3) := by
  refine measurable_pi_iff.2 fun i => ?_
  fin_cases i <;> simp <;> fun_prop

/-- Fubini for the third coordinate. -/
theorem lintegral_space3 {f : Space3 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z = ∫⁻ h : ℝ, ∫⁻ q : ℝ × ℝ, f ![q.1, q.2, h] := by
  have h1 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm
  have h2 := (volume_preserving_finTwoArrow ℝ).symm
  have hf1 : Measurable fun p : ℝ × (Fin 2 → ℝ) =>
      f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm p) :=
    hf.comp (MeasurableEquiv.measurable _)
  rw [← h1.lintegral_comp hf, show (volume : Measure (ℝ × (Fin 2 → ℝ)))
    = (volume : Measure ℝ).prod volume from rfl, lintegral_prod _ hf1.aemeasurable]
  refine lintegral_congr fun h => ?_
  refine (h2.lintegral_comp (hf1.comp (measurable_const.prodMk measurable_id
    : Measurable fun q : Fin 2 → ℝ => (h, q)))).symm.trans ?_
  refine lintegral_congr fun q => ?_
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    MeasurableEquiv.finTwoArrow_symm_apply]
  refine congrArg f ?_
  funext i
  fin_cases i <;> rfl

/-- Polar coordinates of the plane, as an iterated integral. -/
theorem lintegral_plane {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ φ in Ioo (-π) π,
      ENNReal.ofReal r * f (r * cos φ, r * sin φ) := by
  rw [← lintegral_comp_polarCoord_symm, show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π
    from rfl, show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl,
    ← Measure.prod_restrict, lintegral_prod]
  · simp only [polarCoord_symm_apply, smul_eq_mul]
  · have hs : Measurable fun p : ℝ × ℝ => polarCoord.symm p :=
      continuous_polarCoord_symm.measurable
    exact ((measurable_fst.ennreal_ofReal).mul (hf.comp hs)).aemeasurable

theorem lintegral_sin_mul_comp_cos (g : ℝ → ℝ≥0∞) :
    ∫⁻ θ in Ioo 0 π, ENNReal.ofReal (sin θ) * g (cos θ) = ∫⁻ z in Ioo (-1 : ℝ) 1, g z := by
  have himage : cos '' Ioo 0 π = Ioo (-1 : ℝ) 1 := by
    ext z
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      have h1 := strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ (Ioo_subset_Icc_self hθ) hθ.1
      have h2 := strictAntiOn_cos (Ioo_subset_Icc_self hθ) ⟨pi_pos.le, le_rfl⟩ hθ.2
      rw [cos_zero] at h1
      rw [cos_pi] at h2
      exact ⟨h2, h1⟩
    · intro hz
      refine ⟨arccos z, ⟨?_, ?_⟩, cos_arccos hz.1.le hz.2.le⟩
      · exact arccos_pos.2 hz.2
      · exact (arccos_le_pi z).lt_of_ne fun h => (not_le.2 hz.1) (arccos_eq_pi.1 h)
  rw [← himage, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun θ _ => (hasDerivAt_cos θ).hasDerivWithinAt)
    (injOn_cos.mono Ioo_subset_Icc_self)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  rw [abs_neg, abs_of_pos (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)]

theorem lintegral_Ioi_sq_of_lt_one :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * (Iio 1).indicator 1 r
      = ENNReal.ofReal (1 / 3) := by
  have h : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * (Iio 1).indicator 1 r
      = ∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal (r ^ 2) := by
    rw [← setLIntegral_congr (Ioo_ae_eq_Ioc (α := ℝ) (μ := volume) (a := 0) (b := 1)),
      ← Ioi_inter_Iio, inter_comm, ← Measure.restrict_restrict measurableSet_Iio,
      ← lintegral_indicator measurableSet_Iio]
    refine lintegral_congr fun r => ?_
    by_cases hr : r ∈ Iio (1 : ℝ) <;> simp [hr]
  rw [h, ← ofReal_integral_eq_lintegral_ofReal
    ((continuous_pow 2).integrableOn_Ioc) (Filter.Eventually.of_forall fun r => sq_nonneg r),
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  norm_num

/-- **Archimedes' theorem**: in the coordinates height and longitude the surface measure of the
unit sphere is `dz dφ`. -/
theorem lintegral_sphereMeasure_three {F : Space3 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ n, F n ∂sphereMeasure 3
      = ∫⁻ φ in Ioo (-π) π, ∫⁻ z in Ioo (-1 : ℝ) 1, F (spherePoint z φ) := by
  obtain ⟨f, hfdef⟩ : ∃ f : Space3 → ℝ≥0∞, f = fun z =>
    F ((radius z)⁻¹ • z) * (Iio 1).indicator 1 (radius z) := ⟨_, rfl⟩
  have hr : Measurable fun z : Space3 => radius z := by
    unfold radius radiusSq; fun_prop
  have hf : Measurable f := by
    rw [hfdef]
    exact (hF.comp (hr.inv.smul measurable_id)).mul
      ((measurable_one.indicator measurableSet_Iio).comp hr)
  -- polar coordinates of space
  have hleft : ∫⁻ z, f z = ENNReal.ofReal (1 / 3) * ∫⁻ n, F n ∂sphereMeasure 3 := by
    rw [lintegral_eq_lintegral_sphereMeasure hf, ← lintegral_const_mul _ hF]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
    have hn1 : radius n = 1 := by
      rw [radius, radiusSq_eq_dotProduct_self, hn, sqrt_one]
    rw [mul_comm, ← lintegral_Ioi_sq_of_lt_one,
      ← lintegral_const_mul _ (by
        exact (by fun_prop : Measurable fun r : ℝ => ENNReal.ofReal (r ^ 2)).mul
          (measurable_one.indicator measurableSet_Iio))]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr0 => ?_
    have h1 : radius (r • n) = r := by rw [radius_smul, hn1, mul_one, abs_of_pos hr0]
    simp only [hfdef, h1, inv_smul_smul₀ (ne_of_gt hr0)]
    ring
  -- cylindrical and then spherical coordinates
  have hright : ∫⁻ z, f z = ENNReal.ofReal (1 / 3) *
      ∫⁻ φ in Ioo (-π) π, ∫⁻ z in Ioo (-1 : ℝ) 1, F (spherePoint z φ) := by
    have hfv : Measurable fun p : ℝ × ℝ × ℝ => f ![p.1, p.2.1, p.2.2] := hf.comp measurable_vec3
    have h1 : ∫⁻ z, f z = ∫⁻ h : ℝ, ∫⁻ r in Ioi (0 : ℝ), ∫⁻ φ in Ioo (-π) π,
        ENNReal.ofReal r * f ![r * cos φ, r * sin φ, h] := by
      rw [lintegral_space3 hf]
      refine lintegral_congr fun h => ?_
      exact lintegral_plane (hfv.comp (by fun_prop : Measurable fun q : ℝ × ℝ => (q.1, q.2, h)))
    obtain ⟨g, hgdef⟩ : ∃ g : ℝ → ℝ × ℝ → ℝ≥0∞, g = fun φ q =>
        (Ioi (0 : ℝ)).indicator (fun r => ENNReal.ofReal r * f ![r * cos φ, r * sin φ, q.1]) q.2 :=
      ⟨_, rfl⟩
    have hg : Measurable fun p : ℝ × ℝ × ℝ => g p.1 p.2 := by
      rw [hgdef]
      have : Measurable fun p : ℝ × ℝ × ℝ =>
          ENNReal.ofReal p.2.2 * f ![p.2.2 * cos p.1, p.2.2 * sin p.1, p.2.1] :=
        (by fun_prop : Measurable fun p : ℝ × ℝ × ℝ => ENNReal.ofReal p.2.2).mul
          (hfv.comp (by fun_prop : Measurable fun p : ℝ × ℝ × ℝ =>
            (p.2.2 * cos p.1, p.2.2 * sin p.1, p.2.1)))
      exact this.indicator (measurableSet_Ioi.preimage (by fun_prop :
        Measurable fun p : ℝ × ℝ × ℝ => p.2.2))
    have h2 : ∫⁻ z, f z = ∫⁻ φ in Ioo (-π) π, ∫⁻ q : ℝ × ℝ, g φ q := by
      rw [h1]
      have hswap : ∀ h : ℝ, ∫⁻ r in Ioi (0 : ℝ), ∫⁻ φ in Ioo (-π) π,
          ENNReal.ofReal r * f ![r * cos φ, r * sin φ, h]
          = ∫⁻ φ in Ioo (-π) π, ∫⁻ r, g φ (h, r) := by
        intro h
        rw [lintegral_lintegral_swap]
        · refine lintegral_congr fun φ => ?_
          rw [hgdef, ← lintegral_indicator measurableSet_Ioi]
        · exact ((by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1).mul
            (hfv.comp (by fun_prop : Measurable fun p : ℝ × ℝ =>
              (p.1 * cos p.2, p.1 * sin p.2, h)))).aemeasurable
      simp_rw [hswap]
      rw [lintegral_lintegral_swap]
      · refine lintegral_congr fun φ => ?_
        rw [show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl,
          lintegral_prod]
        exact (hg.comp (by fun_prop : Measurable fun q : ℝ × ℝ => (φ, q))).aemeasurable
      · have : Measurable fun p : ℝ × ℝ × ℝ => g p.2.1 (p.1, p.2.2) :=
          hg.comp (by fun_prop : Measurable fun p : ℝ × ℝ × ℝ => (p.2.1, p.1, p.2.2))
        have := this.comp (by fun_prop : Measurable fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.1.2, p.2))
        exact this.lintegral_prod_right'.aemeasurable
    have h3 : ∀ φ, ∫⁻ q : ℝ × ℝ, g φ q = ENNReal.ofReal (1 / 3) *
        ∫⁻ z in Ioo (-1 : ℝ) 1, F (spherePoint z φ) := by
      intro φ
      have hgφ : Measurable (g φ) := hg.comp (by fun_prop : Measurable fun q : ℝ × ℝ => (φ, q))
      have hFφ : Measurable fun z => F (spherePoint z φ) :=
        hF.comp (measurable_spherePoint.comp (by fun_prop : Measurable fun z : ℝ => (z, φ)))
      have hinner : ∀ r ∈ Ioi (0 : ℝ), ∫⁻ θ in Ioo (-π) π,
          ENNReal.ofReal r * g φ (r * cos θ, r * sin θ)
          = (ENNReal.ofReal (r ^ 2) * (Iio 1).indicator 1 r)
            * ∫⁻ z in Ioo (-1 : ℝ) 1, F (spherePoint z φ) := by
        intro r hr0
        have hr0' : 0 < r := hr0
        rw [← lintegral_sin_mul_comp_cos fun z => F (spherePoint z φ),
          ← lintegral_const_mul _ (by
            exact (by fun_prop : Measurable fun θ => ENNReal.ofReal (sin θ)).mul
              (hFφ.comp measurable_cos)),
          ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr_ae ?_
        have h0 : ∀ᵐ θ : ℝ, θ ≠ 0 := Measure.ae_ne volume 0
        filter_upwards [h0] with θ hθ0
        by_cases hθ : θ ∈ Ioo 0 π
        · have hθ' : θ ∈ Ioo (-π) π := ⟨by linarith [pi_pos, hθ.1], hθ.2⟩
          have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
          have hrs : r * sin θ ∈ Ioi (0 : ℝ) := mul_pos hr0' hsin
          have hsq : √(1 - cos θ ^ 2) = sin θ := by
            rw [← sin_sq θ, sqrt_sq hsin.le]
          have hrad : radius ![r * sin θ * cos φ, r * sin θ * sin φ, r * cos θ] = r := by
            have : radiusSq ![r * sin θ * cos φ, r * sin θ * sin φ, r * cos θ] = r ^ 2 := by
              simp only [radiusSq, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val]
              linear_combination r ^ 2 * sin θ ^ 2 * cos_sq_add_sin_sq φ
                + r ^ 2 * sin_sq_add_cos_sq θ
            rw [radius, this, sqrt_sq hr0'.le]
          have hpt : r⁻¹ • ![r * sin θ * cos φ, r * sin θ * sin φ, r * cos θ]
              = spherePoint (cos θ) φ := by
            have : (![r * sin θ * cos φ, r * sin θ * sin φ, r * cos θ] : Space3)
                = r • spherePoint (cos θ) φ := by
              funext i
              fin_cases i <;> simp [spherePoint, hsq, mul_assoc]
            rw [this, inv_smul_smul₀ hr0'.ne']
          rw [indicator_of_mem hθ', indicator_of_mem hθ]
          simp only [hgdef, indicator_of_mem hrs, hfdef, hrad, hpt]
          rw [sq, ENNReal.ofReal_mul hr0'.le, ENNReal.ofReal_mul hr0'.le]
          ring
        · rw [indicator_of_notMem hθ]
          by_cases hθ' : θ ∈ Ioo (-π) π
          · have hneg : θ < 0 :=
              lt_of_le_of_ne (not_lt.1 fun h => hθ ⟨h, hθ'.2⟩) hθ0
            have hsin : sin θ < 0 := sin_neg_of_neg_of_neg_pi_lt hneg hθ'.1
            have hrs : r * sin θ ∉ Ioi (0 : ℝ) := by
              simpa using mul_nonpos_of_nonneg_of_nonpos hr0'.le hsin.le
            rw [indicator_of_mem hθ']
            simp only [hgdef, indicator_of_notMem hrs, mul_zero]
          · rw [indicator_of_notMem hθ']
      rw [lintegral_plane hgφ, setLIntegral_congr_fun measurableSet_Ioi hinner,
        lintegral_mul_const _ (by
          exact (by fun_prop : Measurable fun r : ℝ => ENNReal.ofReal (r ^ 2)).mul
            (measurable_one.indicator measurableSet_Iio)),
        lintegral_Ioi_sq_of_lt_one]
    rw [h2, lintegral_congr h3, lintegral_const_mul]
    have : Measurable fun p : ℝ × ℝ => F (spherePoint p.2 p.1) :=
      hF.comp (measurable_spherePoint.comp measurable_swap)
    exact this.lintegral_prod_right'
  have h := hleft.symm.trans hright
  exact (ENNReal.mul_right_inj (by norm_num) ENNReal.ofReal_ne_top).1 h

/-- The area of the unit sphere is `4π`. -/
theorem sphereMeasure_three_univ : sphereMeasure 3 univ = ENNReal.ofReal (4 * π) := by
  have h := lintegral_sphereMeasure_three (F := 1) measurable_one
  simp only [Pi.one_apply, lintegral_one, Measure.restrict_apply_univ, volume_Ioo,
    lintegral_const] at h
  rw [h, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

end PhysicsMath.Mathematics
