module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import PhysicsMath.Mathematics.BallOverlap
public import PhysicsMath.Mathematics.PolarCoordinatesThree
public import PhysicsMath.Mathematics.RadialLintegralThree
public import PhysicsMath.Mathematics.SphereMoments

/-!
# The integral of `1/|x - y|` over the pairs of points of a ball or an ellipsoid

For a matrix `A` with `det A ≠ 0`, `∬_{B×B} 1/|A(x - y)|` over the ball `B` of radius `R` is the
integral of `1/|x - y|` times the average of `1/|An|` over the unit sphere: the difference of two
points of a ball has a distribution that is invariant under rotations. For the ball itself the
integral is `32π²R⁵/15`. Pure mathematics; no physical assumption is used.

## Main definitions
- `inverseMean A`: the average of `1/|An|` over the unit sphere
- `pairIntegral S`: `∫_S ∫_S 1/|x - y|`

## Main results
- `pairIntegral_ball3`: `32π²R⁵/15`
- `pairIntegral_mulVec_ball3`: for `|det A| = 1` the integral over `A(B)` is that over `B` times
  `inverseMean A`
-/

@[expose] public section

open MeasureTheory Set Real Matrix
open scoped Matrix ENNReal

namespace PhysicsMath.Mathematics

variable {A : Matrix (Fin 3) (Fin 3) ℝ} {R : ℝ}

/-- The average `(4π)⁻¹ ∫ dn/|An|` of `1/|An|` over the unit sphere. -/
noncomputable def inverseMean (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (4 * π)⁻¹ * ∫ n, (radius (A *ᵥ n))⁻¹ ∂sphereMeasure 3

/-- The integral `∫_S ∫_S 1/|x - y|` over the pairs of points of a set. -/
noncomputable def pairIntegral (S : Set Space3) : ℝ :=
  ∫ x in S, ∫ y in S, (radius (x - y))⁻¹

theorem measurable_radius_three : Measurable fun x : Space3 => radius x := by
  unfold radius radiusSq
  fun_prop

theorem measurable_inv_radius_mulVec (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Measurable fun x : Space3 => (radius (A *ᵥ x))⁻¹ := by
  have h : Continuous fun x : Space3 => A *ᵥ x := Continuous.matrix_mulVec continuous_const
    continuous_id
  exact (measurable_radius_three.comp h.measurable).inv

/-- An invertible matrix stretches the length by a factor that is bounded from below. -/
theorem exists_pos_mul_radius_le_radius_mulVec (hA : A.det ≠ 0) :
    ∃ c, 0 < c ∧ ∀ x : Space3, c * radius x ≤ radius (A *ᵥ x) := by
  have hinj : Function.Injective fun x => A *ᵥ x :=
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det A).2 hA.isUnit)
  have hcont : Continuous fun x : Space3 => radius (A *ᵥ x) := by
    have h : Continuous fun x : Space3 => A *ᵥ x :=
      Continuous.matrix_mulVec continuous_const continuous_id
    unfold radius radiusSq
    fun_prop
  have hpos : ∀ n ∈ {n : Space3 | n ⬝ᵥ n = 1}, 0 < radius (A *ᵥ n) := by
    intro n hn
    refine radius_pos fun h0 => ?_
    have hn0 : n = 0 := hinj (by simpa using h0)
    rw [hn0] at hn
    simp at hn
  obtain ⟨c, hc, h⟩ := (isCompact_setOf_dotProduct_self_eq_one (d := 3)).exists_forall_le'
    hcont.continuousOn hpos
  refine ⟨c, hc, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hr := radius_pos hx
  have hn : ((radius x)⁻¹ • x) ⬝ᵥ ((radius x)⁻¹ • x) = 1 := by
    have h1 : x ⬝ᵥ x = radius x ^ 2 := by rw [radius_sq, radiusSq_eq_dotProduct]
    rw [smul_dotProduct, dotProduct_smul, h1, smul_eq_mul, smul_eq_mul]
    field_simp
  have h2 := h _ hn
  rw [mulVec_smul, radius_smul, abs_of_pos (inv_pos.2 hr), inv_mul_eq_div,
    le_div_iff₀ hr] at h2
  exact h2

theorem inv_radius_mulVec_le {c : ℝ} (hc : 0 < c)
    (h : ∀ x : Space3, c * radius x ≤ radius (A *ᵥ x)) (x : Space3) :
    (radius (A *ᵥ x))⁻¹ ≤ c⁻¹ * (radius x)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [← mul_inv]
  exact inv_anti₀ (mul_pos hc (radius_pos hx)) (h x)

theorem integrable_inv_radius_mulVec_sphere (hA : A.det ≠ 0) :
    Integrable (fun n => (radius (A *ᵥ n))⁻¹) (sphereMeasure 3) := by
  have : IsFiniteMeasure (sphereMeasure 3) :=
    ⟨by rw [sphereMeasure_three_univ]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨c, hc, h⟩ := exists_pos_mul_radius_le_radius_mulVec hA
  refine Integrable.of_bound (measurable_inv_radius_mulVec A).aestronglyMeasurable c⁻¹ ?_
  filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
  have h1 : radius n = 1 := by rw [radius, radiusSq_eq_dotProduct, hn, Real.sqrt_one]
  rw [Real.norm_of_nonneg (inv_nonneg.2 (radius_nonneg _))]
  refine (inv_radius_mulVec_le hc h n).trans ?_
  rw [h1, inv_one, mul_one]

/-- A matrix with `|det A| = 1` preserves the volume. -/
theorem measurePreserving_mulVec (hA : |A.det| = 1) :
    MeasurePreserving (fun x : Space3 => A *ᵥ x) volume volume := by
  have hA0 : A.det ≠ 0 := fun h => by simp [h] at hA
  refine ⟨(Continuous.matrix_mulVec continuous_const continuous_id).measurable, ?_⟩
  have h := Real.map_matrix_volume_pi_eq_smul_volume_pi hA0
  rw [abs_inv, hA, inv_one, ENNReal.ofReal_one, one_smul] at h
  exact h

theorem inverseMean_one : inverseMean 1 = 1 := by
  have h : ∀ᵐ n ∂sphereMeasure 3, (radius ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ n))⁻¹ = 1 := by
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
    rw [one_mulVec, radius, radiusSq_eq_dotProduct, hn, Real.sqrt_one, inv_one]
  rw [inverseMean, integral_congr_ae h, integral_const, sphereMeasure_three_real_univ,
    smul_eq_mul, mul_one, inv_mul_cancel₀ (by positivity)]

/-- The volume of the lens as a function on space. -/
private theorem lens_support (s : ℝ) (hs : 2 * R < s) : lensVolume R s = 0 := by
  rw [lensVolume, ite_eq_right (not_le.2 hs)]

theorem measurable_lensVolume (R : ℝ) : Measurable (lensVolume R) := by
  unfold lensVolume
  exact Measurable.ite measurableSet_Iic (by fun_prop) measurable_const

private theorem lensVolume_le {s : ℝ} (hR : 0 < R) (hs : 0 ≤ s) :
    lensVolume R s ≤ (Ioc (-1) (2 * R)).indicator (fun _ => 4 * π / 3 * R ^ 3) s := by
  rcases le_or_gt s (2 * R) with h | h
  swap
  · rw [lens_support s h]
    exact indicator_nonneg (fun _ _ => by positivity) _
  rw [indicator_of_mem (show s ∈ Ioc (-1) (2 * R) from ⟨by linarith, h⟩), lensVolume, ite_eq_left h]
  refine mul_le_of_le_one_right (by positivity) ?_
  have e : 1 - 3 * s / (4 * R) + s ^ 3 / (16 * R ^ 3)
      = 1 - s * (12 * R ^ 2 - s ^ 2) / (16 * R ^ 3) := by
    field_simp
    ring
  have : 0 ≤ s * (12 * R ^ 2 - s ^ 2) / (16 * R ^ 3) := by
    have : s ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ hs h 2
    have : 0 ≤ 12 * R ^ 2 - s ^ 2 := by nlinarith
    positivity
  linarith

private theorem integrable_lens_div (hR : 0 < R) :
    Integrable fun z : Space3 => lensVolume R (radius z) * (radius z)⁻¹ := by
  have hm : Measurable fun z : Space3 => lensVolume R (radius z) * (radius z)⁻¹ :=
    ((measurable_lensVolume R).comp measurable_radius_three).mul measurable_radius_three.inv
  have h0 : ∀ z : Space3, 0 ≤ lensVolume R (radius z) * (radius z)⁻¹ := fun z =>
    mul_nonneg (lensVolume_nonneg hR.le (radius_nonneg _)) (inv_nonneg.2 (radius_nonneg _))
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)]
  set V := 4 * π / 3 * R ^ 3 with hV
  set g : ℝ → ℝ≥0∞ := fun s =>
    ENNReal.ofReal ((Ioc (-1) (2 * R)).indicator (fun _ => V) s * s⁻¹) with hg
  have hgm : Measurable g :=
    ((measurable_const.indicator measurableSet_Ioc).mul measurable_inv).ennreal_ofReal
  have hle : ∀ z : Space3, ENNReal.ofReal (lensVolume R (radius z) * (radius z)⁻¹)
      ≤ g (radius z) := fun z => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (lensVolume_le hR (radius_nonneg _))
      (inv_nonneg.2 (radius_nonneg _)))
  refine (lintegral_mono hle).trans_lt ?_
  have htr : ∫⁻ z : Space3, g (radius z) = ∫⁻ x : EuclideanSpace ℝ (Fin 3), g ‖x‖ := by
    have h := (PiLp.volume_preserving_toLp (Fin 3)).lintegral_comp (hgm.comp measurable_norm)
    simp only [Function.comp_apply] at h
    rw [← h]
    exact lintegral_congr fun z => by rw [radius_eq_norm]
  rw [htr, lintegral_fun_norm_three hgm]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  have hb : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * g r
      ≤ ∫⁻ r in Ioi (0 : ℝ), (Ioc 0 (2 * R)).indicator
        (fun _ => ENNReal.ofReal (2 * R * V)) r := by
    refine setLIntegral_mono (measurable_const.indicator measurableSet_Ioc) fun r hr => ?_
    have hr0 : (0 : ℝ) < r := hr
    by_cases h : r ≤ 2 * R
    · rw [indicator_of_mem (show r ∈ Ioc 0 (2 * R) from ⟨hr0, h⟩), hg]
      dsimp only
      rw [indicator_of_mem (show r ∈ Ioc (-1) (2 * R) from ⟨by linarith, h⟩),
        ← ENNReal.ofReal_mul (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e : r ^ 2 * (V * r⁻¹) = r * V := by field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_right h (by positivity)
    · rw [hg]
      dsimp only
      rw [indicator_of_notMem (show r ∉ Ioc (-1) (2 * R) from fun hm => h hm.2), zero_mul,
        ENNReal.ofReal_zero, mul_zero]
      exact bot_le
  refine hb.trans_lt ?_
  refine lt_of_le_of_lt (setLIntegral_le_lintegral _ _) ?_
  rw [lintegral_indicator_const measurableSet_Ioc, Real.volume_Ioc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private theorem integrable_lens_div_mulVec (hR : 0 < R) (hA : A.det ≠ 0) :
    Integrable fun z : Space3 => lensVolume R (radius z) * (radius (A *ᵥ z))⁻¹ := by
  obtain ⟨c, hc, h⟩ := exists_pos_mul_radius_le_radius_mulVec hA
  refine ((integrable_lens_div hR).const_mul c⁻¹).mono'
    (((measurable_lensVolume R).comp measurable_radius_three).mul
      (measurable_inv_radius_mulVec A)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  have h0 := lensVolume_nonneg hR.le (radius_nonneg z)
  rw [Real.norm_of_nonneg (mul_nonneg h0 (inv_nonneg.2 (radius_nonneg _)))]
  refine (mul_le_mul_of_nonneg_left (inv_radius_mulVec_le hc h z) h0).trans_eq ?_
  ring

/-- In polar coordinates the integral factorizes. -/
private theorem integral_lens_div_mulVec (hR : 0 < R) (hA : A.det ≠ 0) :
    ∫ z : Space3, lensVolume R (radius z) * (radius (A *ᵥ z))⁻¹
      = (∫ r in Ioi (0 : ℝ), r * lensVolume R r)
        * ∫ n, (radius (A *ᵥ n))⁻¹ ∂sphereMeasure 3 := by
  set F : Space3 → ℝ := fun z => lensVolume R (radius z) * (radius (A *ᵥ z))⁻¹ with hF
  have hmp := PiLp.volume_preserving_ofLp (Fin 3)
  have hemb := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
  rw [← hmp.integral_comp hemb F, integral_eq_integral_Ioi_sphereMeasure
    (F := fun x => F (WithLp.ofLp x))
    ((hmp.integrable_comp_emb hemb).2 (integrable_lens_div_mulVec hR hA)),
    ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  have e : (fun n => F (WithLp.ofLp (r • WithLp.toLp 2 n))) =ᵐ[sphereMeasure 3]
      fun n => lensVolume R r * r⁻¹ * (radius (A *ᵥ n))⁻¹ := by
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
    have h1 : radius n = 1 := by rw [radius, radiusSq_eq_dotProduct, hn, Real.sqrt_one]
    simp only [hF, WithLp.ofLp_smul, mulVec_smul, radius_smul, abs_of_pos hr, h1, mul_one,
      mul_inv]
    ring
  simp only [integral_congr_ae e, integral_const_mul, smul_eq_mul]
  field_simp

private theorem integral_mul_lensVolume (hR : 0 < R) :
    ∫ r in Ioi (0 : ℝ), r * lensVolume R r = 8 * π * R ^ 5 / 15 := by
  have h1 : ∫ r in Ioi (0 : ℝ), r * lensVolume R r
      = ∫ r in (0 : ℝ)..(2 * R), 4 * π / 3 * R ^ 3
        * (r - 3 / (4 * R) * r ^ 2 + 1 / (16 * R ^ 3) * r ^ 4) := by
    rw [intervalIntegral.integral_of_le (by positivity)]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (Ioc_subset_Ioi_self : Ioc (0 : ℝ) (2 * R) ⊆ Ioi 0) fun r hr => by
        rw [lens_support r (not_le.1 fun h => hr.2 ⟨hr.1, h⟩), mul_zero]]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    rw [lensVolume, ite_eq_left hr.2]
    field_simp
  have i1 : IntervalIntegrable (fun r : ℝ => r) volume 0 (2 * R) :=
    continuous_id.intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun r : ℝ => 3 / (4 * R) * r ^ 2) volume 0 (2 * R) :=
    (by fun_prop : Continuous fun r : ℝ => 3 / (4 * R) * r ^ 2).intervalIntegrable _ _
  have i4 : IntervalIntegrable (fun r : ℝ => 1 / (16 * R ^ 3) * r ^ 4) volume 0 (2 * R) :=
    (by fun_prop : Continuous fun r : ℝ => 1 / (16 * R ^ 3) * r ^ 4).intervalIntegrable _ _
  rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_add (i1.sub i2) i4,
    intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow, integral_pow]
  have := hR.ne'
  push_cast
  field_simp
  ring

private theorem mem_ball3_sub (x z : Space3) : x - z ∈ ball3 0 R ↔ x ∈ ball3 z R := by
  simp only [ball3, mem_ofPred_eq, sub_zero]

/-- The pair integral of a ball as an integral over the difference of the two points. -/
private theorem integral_ball3_ball3 (hR : 0 < R) (hA : A.det ≠ 0) :
    ∫ x in ball3 0 R, ∫ y in ball3 0 R, (radius (A *ᵥ (x - y)))⁻¹
      = ∫ z : Space3, lensVolume R (radius z) * (radius (A *ᵥ z))⁻¹ := by
  set B := ball3 (0 : Space3) R with hB
  set k : Space3 → ℝ := fun z => (radius (A *ᵥ z))⁻¹ with hk
  set F : Space3 → Space3 → ℝ := fun x z => B.indicator 1 x * (B.indicator 1 (x - z) * k z)
    with hF
  have hBm : MeasurableSet B := measurableSet_ball3 _ _
  have hkm : Measurable k := measurable_inv_radius_mulVec A
  have h1m : Measurable (B.indicator (1 : Space3 → ℝ)) := measurable_const.indicator hBm
  have hFm : Measurable (Function.uncurry F) :=
    (h1m.comp measurable_fst).mul ((h1m.comp (measurable_fst.sub measurable_snd)).mul
      (hkm.comp measurable_snd))
  -- the integral over `x` for a fixed difference `z`
  have hx : ∀ z : Space3, Integrable (fun x => F x z) ∧
      ∫ x, F x z = lensVolume R (radius z) * k z := by
    intro z
    have e : (fun x => F x z) = fun x => (B ∩ ball3 z R).indicator (fun _ => k z) x := by
      funext x
      have h2 : B.indicator (1 : Space3 → ℝ) (x - z) = (ball3 z R).indicator 1 x := by
        by_cases h : x ∈ ball3 z R
        · rw [indicator_of_mem h, indicator_of_mem ((mem_ball3_sub x z).2 h), Pi.one_apply,
            Pi.one_apply]
        · rw [indicator_of_notMem h, indicator_of_notMem (mt (mem_ball3_sub x z).1 h)]
      simp only [hF, h2]
      by_cases hxB : x ∈ B <;> by_cases hxz : x ∈ ball3 z R <;> simp [hxB, hxz]
    have hv := volume_ball3_inter (0 : Space3) z hR.le
    rw [sub_zero, ← hB] at hv
    have hfin : volume (B ∩ ball3 z R) ≠ ⊤ := by
      rw [hv]
      exact ENNReal.ofReal_ne_top
    have hm := hBm.inter (measurableSet_ball3 z R)
    refine ⟨?_, ?_⟩
    · rw [e]
      exact (integrable_indicator_iff hm).2 (integrableOn_const hfin)
    · rw [e, integral_indicator_const _ hm, measureReal_def, hv,
        ENNReal.toReal_ofReal (lensVolume_nonneg hR.le (radius_nonneg _)), smul_eq_mul]
  have hFi : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine (integrable_prod_iff' hFm.aestronglyMeasurable).2
      ⟨ae_of_all _ fun z => (hx z).1, ?_⟩
    have e : (fun z => ∫ x, ‖Function.uncurry F (x, z)‖)
        = fun z => lensVolume R (radius z) * k z := by
      funext z
      rw [← (hx z).2]
      refine integral_congr_ae (ae_of_all _ fun x => Real.norm_of_nonneg ?_)
      exact mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
        (mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
          (inv_nonneg.2 (radius_nonneg _)))
    rw [e]
    exact integrable_lens_div_mulVec hR hA
  have hin : ∀ x, B.indicator (fun x => ∫ y in B, k (x - y)) x = ∫ z, F x z := by
    intro x
    have h2 : ∫ y in B, k (x - y) = ∫ z, B.indicator 1 (x - z) * k z := by
      rw [← integral_indicator hBm, ← integral_sub_left_eq_self _ volume x]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only
      by_cases h : x - z ∈ B
      · rw [indicator_of_mem h, indicator_of_mem h, sub_sub_cancel, Pi.one_apply, one_mul]
      · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
    simp only [hF]
    rw [integral_const_mul, ← h2]
    by_cases hxB : x ∈ B <;> simp [hxB]
  calc ∫ x in B, ∫ y in B, k (x - y)
      = ∫ x, ∫ z, F x z := by
        rw [← integral_indicator hBm]
        exact integral_congr_ae (ae_of_all _ hin)
    _ = ∫ z, ∫ x, F x z := integral_integral_swap hFi
    _ = ∫ z, lensVolume R (radius z) * k z :=
        integral_congr_ae (ae_of_all _ fun z => (hx z).2)

private theorem integral_ball3_ball3_eq (hR : 0 < R) (hA : A.det ≠ 0) :
    ∫ x in ball3 0 R, ∫ y in ball3 0 R, (radius (A *ᵥ (x - y)))⁻¹
      = 32 * π ^ 2 * R ^ 5 / 15 * inverseMean A := by
  rw [integral_ball3_ball3 hR hA, integral_lens_div_mulVec hR hA, integral_mul_lensVolume hR,
    inverseMean]
  have := pi_ne_zero
  field_simp
  ring

/-- **The ball**: `∫_B ∫_B 1/|x - y| = 32π²R⁵/15`. -/
theorem pairIntegral_ball3 (hR : 0 < R) :
    pairIntegral (ball3 0 R) = 32 * π ^ 2 * R ^ 5 / 15 := by
  have h := integral_ball3_ball3_eq (A := 1) hR (by simp)
  simp only [one_mulVec, inverseMean_one, mul_one] at h
  exact h

/-- **The ellipsoid** `A(B)` of the volume of the ball `B`: its pair integral is that of the ball
times the average of `1/|An|` over the unit sphere. -/
theorem pairIntegral_mulVec_ball3 (hR : 0 < R) (hA : |A.det| = 1) :
    pairIntegral ((A *ᵥ ·) '' ball3 0 R) = pairIntegral (ball3 0 R) * inverseMean A := by
  have hA0 : A.det ≠ 0 := fun h => by simp [h] at hA
  have hu : IsUnit A.det := hA0.isUnit
  have hmp := measurePreserving_mulVec hA
  have hemb : MeasurableEmbedding fun x : Space3 => A *ᵥ x :=
    hmp.measurable.measurableEmbedding
      (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det A).2 hu))
  have h : pairIntegral ((A *ᵥ ·) '' ball3 0 R)
      = ∫ x in ball3 0 R, ∫ y in ball3 0 R, (radius (A *ᵥ (x - y)))⁻¹ := by
    rw [pairIntegral, hmp.setIntegral_image_emb hemb]
    refine setIntegral_congr_fun (measurableSet_ball3 _ _) fun x _ => ?_
    rw [hmp.setIntegral_image_emb hemb]
    simp only [mulVec_sub]
  rw [h, integral_ball3_ball3_eq hR hA0, pairIntegral_ball3 hR]

end PhysicsMath.Mathematics
