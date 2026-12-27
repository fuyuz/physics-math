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
# The unit sphere of three-dimensional space and reflections

Polar coordinates, rotations, Archimedes' theorem (the surface measure of the sphere is `dz dφ`)
and its consequences for the reflection `w ↦ w - 2 (w·n) n`. Pure mathematics; no physical
assumption is used.

## Main results
- `lintegral_eq_lintegral_sphereMeasure`: polar coordinates
- `lintegral_sphereMeasure_three`: `∫ F dn = ∫_{-π}^{π} ∫_{-1}^{1} F(√(1-z²) cos φ,
  √(1-z²) sin φ, z) dz dφ`
- `lintegral_sphereMeasure_lower`: the projection of a hemisphere onto the disk
- `lintegral_sphereMeasure_reflect`: `∫ (w·n)₋ h(w - 2 (w·n) n) dn = |w|/4 ∫ h(|w| m) dm`, the
  image of `(w·n)₋ dn` under the reflection is uniform on the sphere of radius `|w|`
- `ae_reflect_dotProduct_ne_zero`: the reflected vector avoids a given plane almost surely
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

/-! ## Rotations -/

/-- A linear isometry of space, acting on Cartesian components. -/
noncomputable def isometryMap (L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (x : Space3) : Space3 :=
  WithLp.ofLp (L (WithLp.toLp 2 x))

variable (L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))

theorem continuous_isometryMap : Continuous (isometryMap L) :=
  (PiLp.continuous_ofLp 2 _).comp (L.continuous.comp (PiLp.continuous_toLp 2 _))

theorem measurable_isometryMap : Measurable (isometryMap L) :=
  (continuous_isometryMap L).measurable

theorem isometryMap_add (x y : Space3) :
    isometryMap L (x + y) = isometryMap L x + isometryMap L y := by
  simp [isometryMap, WithLp.toLp_add, WithLp.ofLp_add]

theorem isometryMap_smul (c : ℝ) (x : Space3) : isometryMap L (c • x) = c • isometryMap L x := by
  simp [isometryMap, WithLp.toLp_smul, WithLp.ofLp_smul]

theorem isometryMap_sub (x y : Space3) :
    isometryMap L (x - y) = isometryMap L x - isometryMap L y := by
  simp [isometryMap, WithLp.toLp_sub, WithLp.ofLp_sub]

@[simp]
theorem isometryMap_symm_apply (x : Space3) : isometryMap L.symm (isometryMap L x) = x := by
  simp [isometryMap]

@[simp]
theorem isometryMap_apply_symm (x : Space3) : isometryMap L (isometryMap L.symm x) = x := by
  simp [isometryMap]

theorem dotProduct_eq_inner (x y : Space3) :
    x ⬝ᵥ y = inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 y) := by
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  simp

theorem dotProduct_isometryMap (x y : Space3) :
    isometryMap L x ⬝ᵥ isometryMap L y = x ⬝ᵥ y := by
  rw [dotProduct_eq_inner, dotProduct_eq_inner]
  simp [isometryMap]

theorem radiusSq_isometryMap (x : Space3) : radiusSq (isometryMap L x) = radiusSq x := by
  simp only [radiusSq_eq_dotProduct_self, dotProduct_isometryMap]

theorem radius_isometryMap (x : Space3) : radius (isometryMap L x) = radius x := by
  rw [radius, radius, radiusSq_isometryMap]

theorem reflect_isometryMap (n w : Space3) :
    reflect (isometryMap L n) (isometryMap L w) = isometryMap L (reflect n w) := by
  simp only [reflect, dotProduct_isometryMap, isometryMap_sub, isometryMap_smul]

theorem measurePreserving_isometryMap : MeasurePreserving (isometryMap L) :=
  (PiLp.volume_preserving_ofLp (Fin 3)).comp
    (L.measurePreserving.comp (PiLp.volume_preserving_toLp (Fin 3)))

theorem measurePreserving_isometryMap_sphereMeasure :
    MeasurePreserving (isometryMap L) (sphereMeasure 3) (sphereMeasure 3) := by
  refine ⟨measurable_isometryMap L, ?_⟩
  set E := EuclideanSpace ℝ (Fin 3)
  set μ := (volume : Measure E).toSphere with hμ
  have hmem : ∀ n : sphere (0 : E) 1, L n ∈ sphere (0 : E) 1 := fun n => by
    rw [mem_sphere_zero_iff_norm, L.norm_map, norm_eq_of_mem_sphere n]
  set R : sphere (0 : E) 1 → sphere (0 : E) 1 := fun n => ⟨L n, hmem n⟩ with hR
  have hRm : Measurable R :=
    (Continuous.subtype_mk (L.continuous.comp continuous_subtypeVal) _).measurable
  have h : μ.map R = μ := by
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply hRm hs, hμ, Measure.toSphere_apply' _ (hRm hs),
      Measure.toSphere_apply' _ hs]
    have himg : ((↑) : sphere (0 : E) 1 → E) '' (R ⁻¹' s)
        = L ⁻¹' (((↑) : sphere (0 : E) 1 → E) '' s) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨R y, hy, rfl⟩
      · rintro ⟨y, hy, hxy⟩
        have hx : x ∈ sphere (0 : E) 1 := by
          rw [mem_sphere_zero_iff_norm, ← L.norm_map, ← hxy, norm_eq_of_mem_sphere y]
        have : R ⟨x, hx⟩ = y := Subtype.ext hxy.symm
        exact ⟨⟨x, hx⟩, by rw [mem_preimage, this]; exact hy, rfl⟩
    have hsmul : ∀ (A : Set ℝ) (B : Set E), A • (L ⁻¹' B) = L ⁻¹' (A • B) := by
      intro A B
      ext x
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        exact ⟨a, ha, L b, hb, (L.map_smul a b).symm⟩
      · rintro ⟨a, ha, b, hb, hab⟩
        refine ⟨a, ha, L.symm b, by simpa using hb, ?_⟩
        apply L.injective
        simpa using hab
    have hpre : ∀ A : Set E, volume (L ⁻¹' A) = volume A := fun A =>
      L.measurePreserving.measure_preimage_emb L.toHomeomorph.measurableEmbedding A
    rw [himg, hsmul, hpre]
  unfold sphereMeasure
  rw [Measure.map_map (measurable_isometryMap L) measurable_ofLp_sphere]
  have hcomp : (isometryMap L ∘
      fun n : sphere (0 : E) 1 => WithLp.ofLp (n : E))
      = (fun n : sphere (0 : E) 1 => WithLp.ofLp (n : E)) ∘ R := by
    funext n
    simp [isometryMap, hR]
  rw [hcomp, ← Measure.map_map measurable_ofLp_sphere hRm, ← hμ, h]

theorem lintegral_sphereMeasure_isometryMap {F : Space3 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ n, F (isometryMap L n) ∂sphereMeasure 3 = ∫⁻ n, F n ∂sphereMeasure 3 :=
  (measurePreserving_isometryMap_sphereMeasure L).lintegral_comp hF

/-- Every vector can be rotated (here: reflected) onto the third axis. -/
theorem exists_isometryMap_eq_axis (w : Space3) :
    ∃ L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      isometryMap L w = ![0, 0, radius w] := by
  set a : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 w with ha
  set b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, radius w] with hb
  have hab : ‖a‖ = ‖b‖ := by
    rw [ha, hb, ← radius_eq_norm, ← radius_eq_norm]
    have : radiusSq ![0, 0, radius w] = radius w ^ 2 := by
      simp [radiusSq, Fin.sum_univ_three]
    conv_rhs => rw [radius, this, sqrt_sq (radius_nonneg w)]
  refine ⟨Submodule.reflection (ℝ ∙ (a - b))ᗮ, ?_⟩
  rw [isometryMap, ← ha, Submodule.reflection_sub hab, hb]

/-! ## The lower hemisphere and the reflection -/

theorem lintegral_lower_radial (G : ℝ → ℝ≥0∞) :
    ∫⁻ z in Ioo (-1 : ℝ) 1, ENNReal.ofReal (-z) * G (√(1 - z ^ 2))
      = ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r * G r := by
  have h1 : ∫⁻ z in Ioo (-1 : ℝ) 1, ENNReal.ofReal (-z) * G (√(1 - z ^ 2))
      = ∫⁻ z in Ioo (-1 : ℝ) 0, ENNReal.ofReal (-z) * G (√(1 - z ^ 2)) := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ Ioo (-1 : ℝ) 0
    · rw [indicator_of_mem hz,
        indicator_of_mem (show z ∈ Ioo (-1 : ℝ) 1 from ⟨hz.1, hz.2.trans one_pos⟩)]
    · rw [indicator_of_notMem hz]
      by_cases hz' : z ∈ Ioo (-1 : ℝ) 1
      · have : 0 ≤ z := not_lt.1 fun h => hz ⟨hz'.1, h⟩
        rw [indicator_of_mem hz', ENNReal.ofReal_of_nonpos (by linarith), zero_mul]
      · rw [indicator_of_notMem hz']
  have hpos : ∀ z ∈ Ioo (-1 : ℝ) 0, 0 < 1 - z ^ 2 := fun z hz => by
    have h1 : -1 < z := hz.1
    have h2 : z < 0 := hz.2
    nlinarith
  have hderiv : ∀ z ∈ Ioo (-1 : ℝ) 0, HasDerivAt (fun z => √(1 - z ^ 2)) (-z / √(1 - z ^ 2)) z := by
    intro z hz
    have h := ((hasDerivAt_pow 2 z).const_sub 1).sqrt (hpos z hz).ne'
    convert h using 1
    push_cast
    ring
  have hinj : InjOn (fun z => √(1 - z ^ 2)) (Ioo (-1 : ℝ) 0) := by
    intro a ha b hb h
    have h2 := (sqrt_inj (hpos a ha).le (hpos b hb).le).1 h
    have ha2 : a < 0 := ha.2
    have hb2 : b < 0 := hb.2
    have : (a - b) * (a + b) = 0 := by linear_combination -h2
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have himage : (fun z => √(1 - z ^ 2)) '' Ioo (-1 : ℝ) 0 = Ioo (0 : ℝ) 1 := by
    ext r
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨sqrt_pos.2 (hpos z hz), ?_⟩
      have h2 : z < 0 := hz.2
      rw [sqrt_lt' one_pos]
      nlinarith
    · intro hr
      have hr1 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
      refine ⟨-√(1 - r ^ 2), ⟨?_, ?_⟩, ?_⟩
      · rw [neg_lt_neg_iff, sqrt_lt' one_pos]
        nlinarith [hr.1]
      · exact neg_lt_zero.2 (sqrt_pos.2 hr1)
      · change √(1 - (-√(1 - r ^ 2)) ^ 2) = r
        rw [neg_sq, sq_sqrt hr1.le, sub_sub_cancel, sqrt_sq hr.1.le]
  rw [h1, ← himage, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun z hz => (hderiv z hz).hasDerivWithinAt) hinj]
  refine setLIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
  have h2 : z < 0 := hz.2
  have hs : 0 < √(1 - z ^ 2) := sqrt_pos.2 (hpos z hz)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _),
    abs_of_nonneg (div_nonneg (by linarith) hs.le), div_mul_cancel₀ _ hs.ne']

/-- Polar coordinates of the unit disk. -/
theorem lintegral_disk {G : ℝ × ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ q in {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 1}, G q
      = ∫⁻ φ in Ioo (-π) π, ∫⁻ r in Ioo (0 : ℝ) 1,
        ENNReal.ofReal r * G (r * cos φ, r * sin φ) := by
  have hD : MeasurableSet {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 1} :=
    measurableSet_lt (by fun_prop) measurable_const
  have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 * G (p.1 * cos p.2, p.1 * sin p.2) :=
    (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1).mul
      (hG.comp (by fun_prop))
  rw [← lintegral_indicator hD, lintegral_plane (hG.indicator hD)]
  have hswap : AEMeasurable (Function.uncurry fun φ r : ℝ =>
      ENNReal.ofReal r * G (r * cos φ, r * sin φ))
      ((volume.restrict (Ioo (-π) π)).prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
    (hm.comp measurable_swap).aemeasurable
  conv_rhs => rw [lintegral_lintegral_swap hswap]
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun r => ?_
  have hmem : ∀ φ : ℝ, 0 < r → ((r * cos φ, r * sin φ) ∈ {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 1}
      ↔ r < 1) := by
    intro φ hr
    have : (r * cos φ) ^ 2 + (r * sin φ) ^ 2 = r ^ 2 := by
      linear_combination r ^ 2 * cos_sq_add_sin_sq φ
    rw [mem_ofPred_eq, this]
    exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  by_cases hr : 0 < r
  · by_cases hr1 : r < 1
    · rw [indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr),
        indicator_of_mem (show r ∈ Ioo (0 : ℝ) 1 from ⟨hr, hr1⟩)]
      exact lintegral_congr fun φ => by rw [indicator_of_mem ((hmem φ hr).2 hr1)]
    · rw [indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr),
        indicator_of_notMem (show r ∉ Ioo (0 : ℝ) 1 from fun h => hr1 h.2)]
      simp [indicator_of_notMem (mt (hmem _ hr).1 hr1)]
  · rw [indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr),
      indicator_of_notMem (show r ∉ Ioo (0 : ℝ) 1 from fun h => hr h.1)]

/-- The projection of the lower hemisphere onto the unit disk: `|n₃| dn = dn₁ dn₂`. -/
theorem lintegral_sphereMeasure_lower {G : ℝ × ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ n, ENNReal.ofReal (-n 2) * G (n 0, n 1) ∂sphereMeasure 3
      = ∫⁻ q in {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 1}, G q := by
  have hF : Measurable fun n : Space3 => ENNReal.ofReal (-n 2) * G (n 0, n 1) :=
    (by fun_prop : Measurable fun n : Space3 => ENNReal.ofReal (-n 2)).mul
      (hG.comp (by fun_prop))
  rw [lintegral_sphereMeasure_three hF, lintegral_disk hG]
  refine lintegral_congr fun φ => ?_
  have h := lintegral_lower_radial fun r => G (r * cos φ, r * sin φ)
  simpa [spherePoint] using h

theorem lintegral_double_angle (G : ℝ → ℝ → ℝ≥0∞) :
    ∫⁻ r in Ioo (0 : ℝ) 1,
        ENNReal.ofReal r * G (2 * r ^ 2 - 1) (2 * r * √(1 - r ^ 2))
      = ENNReal.ofReal (1 / 4) * ∫⁻ z in Ioo (-1 : ℝ) 1, G z (√(1 - z ^ 2)) := by
  have hinj : InjOn (fun r : ℝ => 2 * r ^ 2 - 1) (Ioo 0 1) := by
    intro a ha b hb h
    have ha1 : 0 < a := ha.1
    have hb1 : 0 < b := hb.1
    have : (a - b) * (a + b) = 0 := by
      have h' : 2 * a ^ 2 - 1 = 2 * b ^ 2 - 1 := h
      linear_combination h' / 2
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have himage : (fun r : ℝ => 2 * r ^ 2 - 1) '' Ioo 0 1 = Ioo (-1 : ℝ) 1 := by
    ext z
    constructor
    · rintro ⟨r, hr, rfl⟩
      have h1 : 0 < r := hr.1
      have h2 : r < 1 := hr.2
      exact ⟨by change -1 < 2 * r ^ 2 - 1; nlinarith, by change 2 * r ^ 2 - 1 < 1; nlinarith⟩
    · intro hz
      have h1 : -1 < z := hz.1
      have h2 : z < 1 := hz.2
      refine ⟨√((z + 1) / 2), ⟨sqrt_pos.2 (by linarith), ?_⟩, ?_⟩
      · rw [sqrt_lt' one_pos]
        linarith
      · change 2 * √((z + 1) / 2) ^ 2 - 1 = z
        rw [sq_sqrt (by linarith)]
        ring
  have hderiv : ∀ r : ℝ, HasDerivAt (fun r : ℝ => 2 * r ^ 2 - 1) (4 * r) r := by
    intro r
    have h := ((hasDerivAt_pow 2 r).const_mul 2).sub_const 1
    convert h using 1
    push_cast
    ring
  have h : ∫⁻ z in Ioo (-1 : ℝ) 1, G z (√(1 - z ^ 2))
      = ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal 4 *
        (ENNReal.ofReal r * G (2 * r ^ 2 - 1) (2 * r * √(1 - r ^ 2))) := by
    rw [← himage, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun r _ => (hderiv r).hasDerivWithinAt) hinj]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have h1 : 0 < r := hr.1
    have h2 : r < 1 := hr.2
    have hs : √(1 - (2 * r ^ 2 - 1) ^ 2) = 2 * r * √(1 - r ^ 2) := by
      have : 1 - (2 * r ^ 2 - 1) ^ 2 = (2 * r) ^ 2 * (1 - r ^ 2) := by ring
      rw [this, sqrt_mul (sq_nonneg _), sqrt_sq (by linarith)]
    rw [hs, abs_of_pos (by linarith), ENNReal.ofReal_mul (by norm_num), mul_assoc]
  rw [h, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- The reflection formula for a vector along the third axis. -/
private theorem lintegral_reflect_axis {r : ℝ} (hr : 0 ≤ r) {h : Space3 → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ n, ENNReal.ofReal (-(![0, 0, r] ⬝ᵥ n)) * h (reflect n ![0, 0, r]) ∂sphereMeasure 3
      = ENNReal.ofReal (r / 4) * ∫⁻ m, h (r • m) ∂sphereMeasure 3 := by
  set G : ℝ × ℝ → ℝ≥0∞ := fun q => h ![r * (2 * q.1 * √(1 - q.1 ^ 2 - q.2 ^ 2)),
    r * (2 * q.2 * √(1 - q.1 ^ 2 - q.2 ^ 2)), r * (2 * (q.1 ^ 2 + q.2 ^ 2) - 1)] with hGdef
  have hG : Measurable G := by
    refine hh.comp (measurable_pi_iff.2 fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have hdot : ∀ n : Space3, ![0, 0, r] ⬝ᵥ n = r * n 2 := fun n => by
    simp [dotProduct, Fin.sum_univ_three]
  have h1 : ∫⁻ n, ENNReal.ofReal (-(![0, 0, r] ⬝ᵥ n)) * h (reflect n ![0, 0, r]) ∂sphereMeasure 3
      = ENNReal.ofReal r * ∫⁻ n, ENNReal.ofReal (-n 2) * G (n 0, n 1) ∂sphereMeasure 3 := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
    rw [hdot]
    by_cases h2 : n 2 ≤ 0
    · have hsq : √(1 - n 0 ^ 2 - n 1 ^ 2) = -n 2 := by
        have : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
          rw [← hn]
          simp [dotProduct, Fin.sum_univ_three, sq]
        rw [show 1 - n 0 ^ 2 - n 1 ^ 2 = (-n 2) ^ 2 by linear_combination -this,
          sqrt_sq (by linarith)]
      have hrefl : reflect n ![0, 0, r] = ![r * (2 * n 0 * √(1 - n 0 ^ 2 - n 1 ^ 2)),
          r * (2 * n 1 * √(1 - n 0 ^ 2 - n 1 ^ 2)), r * (2 * (n 0 ^ 2 + n 1 ^ 2) - 1)] := by
        have : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
          rw [← hn]
          simp [dotProduct, Fin.sum_univ_three, sq]
        rw [hsq]
        unfold reflect
        rw [hdot]
        funext i
        fin_cases i <;> simp
        · ring
        · ring
        · linear_combination -(2 * r) * this
      rw [hGdef]
      dsimp only
      rw [← hrefl, ← mul_assoc (ENNReal.ofReal r), ← ENNReal.ofReal_mul hr, mul_neg]
    · have h3 : 0 ≤ r * n 2 := mul_nonneg hr (le_of_not_ge h2)
      rw [ENNReal.ofReal_of_nonpos (by linarith : -(r * n 2) ≤ 0),
        ENNReal.ofReal_of_nonpos (by linarith [le_of_not_ge h2] : -n 2 ≤ 0)]
      simp
  have h2 : ∫⁻ q in {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 1}, G q
      = ENNReal.ofReal (1 / 4) * ∫⁻ m, h (r • m) ∂sphereMeasure 3 := by
    have hh' : Measurable fun m : Space3 => h (r • m) := hh.comp (measurable_const_smul r)
    have hmm : Measurable fun p : ℝ × ℝ => h (r • spherePoint p.2 p.1) :=
      hh'.comp (measurable_spherePoint.comp measurable_swap)
    rw [lintegral_disk hG, lintegral_sphereMeasure_three hh',
      ← lintegral_const_mul _ (by exact hmm.lintegral_prod_right')]
    refine lintegral_congr fun φ => ?_
    have := lintegral_double_angle fun z s => h (r • ![s * cos φ, s * sin φ, z])
    refine Eq.trans ?_ (this.trans rfl)
    refine setLIntegral_congr_fun measurableSet_Ioo fun ρ _ => ?_
    have hρ : (ρ * cos φ) ^ 2 + (ρ * sin φ) ^ 2 = ρ ^ 2 := by
      linear_combination ρ ^ 2 * cos_sq_add_sin_sq φ
    have hρ' : 1 - (ρ * cos φ) ^ 2 - (ρ * sin φ) ^ 2 = 1 - ρ ^ 2 := by
      linear_combination -hρ
    simp only [hGdef, hρ, hρ']
    congr 2
    funext i
    fin_cases i
    · change r * (2 * (ρ * cos φ) * √(1 - ρ ^ 2)) = r * (2 * ρ * √(1 - ρ ^ 2) * cos φ)
      ring
    · change r * (2 * (ρ * sin φ) * √(1 - ρ ^ 2)) = r * (2 * ρ * √(1 - ρ ^ 2) * sin φ)
      ring
    · rfl
  rw [h1, lintegral_sphereMeasure_lower hG, h2, ← mul_assoc, ← ENNReal.ofReal_mul hr,
    mul_one_div]

/-- **The reflection scatters isotropically**: the image of the measure `(w·n)₋ dn` under
`n ↦ w - 2 (w·n) n` is `|w|/4` times the surface measure, scaled to the radius `|w|`. -/
theorem lintegral_sphereMeasure_reflect (w : Space3) {h : Space3 → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ n, ENNReal.ofReal (-(w ⬝ᵥ n)) * h (reflect n w) ∂sphereMeasure 3
      = ENNReal.ofReal (radius w / 4) * ∫⁻ m, h (radius w • m) ∂sphereMeasure 3 := by
  obtain ⟨L, hL⟩ := exists_isometryMap_eq_axis w
  have hw : w = isometryMap L.symm ![0, 0, radius w] := by rw [← hL, isometryMap_symm_apply]
  have hh' : Measurable fun x => h (isometryMap L.symm x) := hh.comp (measurable_isometryMap _)
  have hF : Measurable fun n => ENNReal.ofReal (-(w ⬝ᵥ n)) * h (reflect n w) := by
    have h1 : Measurable fun n : Space3 => reflect n w :=
      measurable_reflect.comp (measurable_id.prodMk measurable_const)
    have h2 : Measurable fun n : Space3 => ENNReal.ofReal (-(w ⬝ᵥ n)) := by
      unfold dotProduct; fun_prop
    exact h2.mul (hh.comp h1)
  rw [← lintegral_sphereMeasure_isometryMap L.symm hF]
  have h1 : ∀ n, ENNReal.ofReal (-(w ⬝ᵥ isometryMap L.symm n))
        * h (reflect (isometryMap L.symm n) w)
      = ENNReal.ofReal (-(![0, 0, radius w] ⬝ᵥ n))
        * h (isometryMap L.symm (reflect n ![0, 0, radius w])) := by
    intro n
    conv_lhs => rw [hw]
    rw [dotProduct_isometryMap, reflect_isometryMap]
  rw [lintegral_congr h1, lintegral_reflect_axis (radius_nonneg w) hh']
  congr 1
  simp only [isometryMap_smul]
  exact lintegral_sphereMeasure_isometryMap L.symm
    (hh.comp (measurable_const_smul (radius w)))

/-- `∫ (w·n)₋ dn = π |w|`: the cross section of the unit sphere. -/
theorem lintegral_sphereMeasure_neg_dotProduct (w : Space3) :
    ∫⁻ n, ENNReal.ofReal (-(w ⬝ᵥ n)) ∂sphereMeasure 3 = ENNReal.ofReal (π * radius w) := by
  have h := lintegral_sphereMeasure_reflect w (h := 1) measurable_one
  simp only [Pi.one_apply, mul_one, lintegral_one] at h
  rw [h, sphereMeasure_three_univ,
    ← ENNReal.ofReal_mul (div_nonneg (radius_nonneg w) (by norm_num))]
  congr 1
  ring

/-- `∫ (w·n)₊ dn = π |w|`. -/
theorem lintegral_sphereMeasure_dotProduct (w : Space3) :
    ∫⁻ n, ENNReal.ofReal (w ⬝ᵥ n) ∂sphereMeasure 3 = ENNReal.ofReal (π * radius w) := by
  have h := lintegral_sphereMeasure_neg_dotProduct (-w)
  simpa only [neg_dotProduct, neg_neg, radius_neg] using h

/-- A plane through the origin has no surface measure on the sphere. -/
theorem ae_sphereMeasure_dotProduct_ne_zero {m : Space3} (hm : m ≠ 0) :
    ∀ᵐ n ∂sphereMeasure 3, m ⬝ᵥ n ≠ 0 := by
  obtain ⟨L, hL⟩ := exists_isometryMap_eq_axis m
  set F : Space3 → ℝ≥0∞ := {n : Space3 | m ⬝ᵥ n = 0}.indicator 1 with hFdef
  have hS : MeasurableSet {n : Space3 | m ⬝ᵥ n = 0} := by
    refine measurableSet_eq_fun ?_ measurable_const
    unfold dotProduct; fun_prop
  have hF : Measurable F := measurable_one.indicator hS
  have h0 : ∫⁻ n, F n ∂sphereMeasure 3 = 0 := by
    have hF' : Measurable fun n => F (isometryMap L.symm n) :=
      hF.comp (measurable_isometryMap _)
    rw [← lintegral_sphereMeasure_isometryMap L.symm hF, lintegral_sphereMeasure_three hF']
    have : ∀ φ, ∫⁻ z in Ioo (-1 : ℝ) 1, F (isometryMap L.symm (spherePoint z φ)) = 0 := by
      intro φ
      rw [← lintegral_zero (μ := volume.restrict (Ioo (-1 : ℝ) 1))]
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [Measure.ae_ne volume (0 : ℝ)] with z hz
      rw [hFdef, indicator_of_notMem]
      intro h
      have h' : m ⬝ᵥ isometryMap L.symm (spherePoint z φ) = 0 := h
      have : m ⬝ᵥ isometryMap L.symm (spherePoint z φ) = radius m * z := by
        rw [← dotProduct_isometryMap L, isometryMap_apply_symm, hL]
        simp [dotProduct, Fin.sum_univ_three, spherePoint]
      rw [this] at h'
      exact hz ((mul_eq_zero.1 h').resolve_left (radius_pos hm).ne')
    simp [this]
  rw [hFdef, lintegral_indicator_one hS] at h0
  rw [ae_iff]
  simpa using h0

/-- The reflected vector avoids a given plane, for almost all normals of the hemisphere. -/
theorem ae_reflect_dotProduct_ne_zero {w m : Space3} (hm : m ≠ 0) :
    ∀ᵐ n ∂sphereMeasure 3, w ⬝ᵥ n < 0 → m ⬝ᵥ reflect n w ≠ 0 := by
  by_cases hw : w = 0
  · simp [hw]
  set S : Set Space3 := {x | m ⬝ᵥ x = 0} with hSdef
  have hS : MeasurableSet S := by
    refine measurableSet_eq_fun ?_ measurable_const
    unfold dotProduct; fun_prop
  have h := lintegral_sphereMeasure_reflect w (h := S.indicator 1) (measurable_one.indicator hS)
  have h0 : ∫⁻ x, S.indicator 1 (radius w • x) ∂sphereMeasure 3 = 0 := by
    rw [← lintegral_zero (μ := sphereMeasure 3)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_sphereMeasure_dotProduct_ne_zero hm] with x hx
    refine indicator_of_notMem ?_ _
    rw [hSdef, mem_ofPred_eq, dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero (radius_pos hw).ne' hx
  rw [h0, mul_zero, lintegral_eq_zero_iff] at h
  · filter_upwards [h] with n hn hwn hmn
    simp only [Pi.zero_apply] at hn
    rw [indicator_of_mem (show reflect n w ∈ S from hmn), Pi.one_apply, mul_one,
      ENNReal.ofReal_eq_zero] at hn
    linarith
  · have h1 : Measurable fun n : Space3 => reflect n w :=
      measurable_reflect.comp (measurable_id.prodMk measurable_const)
    have h2 : Measurable fun n : Space3 => ENNReal.ofReal (-(w ⬝ᵥ n)) := by
      unfold dotProduct; fun_prop
    exact h2.mul ((measurable_one.indicator hS).comp h1)

end PhysicsMath.Mathematics
