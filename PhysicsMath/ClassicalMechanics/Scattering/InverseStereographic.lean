module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The surface measure of the sphere in inverse stereographic coordinates

The map `b ↦ (2 σ c b, |b|² - c²)/(|b|² + c²)`, `σ = ±1`, `c > 0`, sends the plane `ℝ²`
bijectively to the unit sphere of `ℝ³` without the north pole. The surface measure of a set of
directions is the integral of `4 c²/(|b|² + c²)²` over its preimage. The proof computes the volume
of the cone over the set with the change of variables `(b, r) ↦ r w(b)`, whose Jacobian is
`4 c² r²/(|b|² + c²)²`. No physics is used in this file.

The surface measure of the unit sphere of `ℝ³` is Mathlib's `volume.toSphere`, with total mass
`4π`.

## Main definitions
- `stereoCoord`: the map, in coordinates

## Main results
- `toSphere_eq_lintegral_stereo`: the surface measure as an integral over the plane

## References
- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, Springer, 2nd ed. 1989
-/

@[expose] public section

open MeasureTheory Set Metric
open scoped Pointwise ENNReal InnerProductSpace

namespace PhysicsMath.ClassicalMechanics.Scattering

variable {c σ : ℝ}

/-- The point `(2 σ c b₀, 2 σ c b₁, b₀² + b₁² - c²)/(b₀² + b₁² + c²)` of the unit sphere. -/
noncomputable def stereoCoord (c σ b₀ b₁ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![2 * σ * c * b₀ / (b₀ ^ 2 + b₁ ^ 2 + c ^ 2),
    2 * σ * c * b₁ / (b₀ ^ 2 + b₁ ^ 2 + c ^ 2),
    (b₀ ^ 2 + b₁ ^ 2 - c ^ 2) / (b₀ ^ 2 + b₁ ^ 2 + c ^ 2)]

theorem stereo_denom_pos (hc : c ≠ 0) (b₀ b₁ : ℝ) : 0 < b₀ ^ 2 + b₁ ^ 2 + c ^ 2 :=
  add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_pos_of_ne_zero hc)

theorem norm_stereoCoord (hc : c ≠ 0) (hσ : σ ^ 2 = 1) (b₀ b₁ : ℝ) :
    ‖stereoCoord c σ b₀ b₁‖ = 1 := by
  have hN := (stereo_denom_pos hc b₀ b₁).ne'
  have h : ‖stereoCoord c σ b₀ b₁‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [stereoCoord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hN)]
    linear_combination (4 * c ^ 2 * (b₀ ^ 2 + b₁ ^ 2)) * hσ
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-- The third coordinate is smaller than `1`: the north pole is not reached. -/
theorem stereoCoord_two_lt_one (hc : c ≠ 0) (b₀ b₁ : ℝ) : stereoCoord c σ b₀ b₁ 2 < 1 := by
  simp only [stereoCoord, Matrix.cons_val]
  rw [div_lt_one (stereo_denom_pos hc b₀ b₁)]
  linarith [sq_pos_of_ne_zero hc]

/-- The inverse map: `b = σ c (w₀, w₁)/(1 - w₂)`. -/
theorem stereoCoord_inverse (hc : c ≠ 0) (hσ : σ ^ 2 = 1) (b₀ b₁ : ℝ) :
    σ * c * stereoCoord c σ b₀ b₁ 0 / (1 - stereoCoord c σ b₀ b₁ 2) = b₀
      ∧ σ * c * stereoCoord c σ b₀ b₁ 1 / (1 - stereoCoord c σ b₀ b₁ 2) = b₁ := by
  have hN := (stereo_denom_pos hc b₀ b₁).ne'
  have h2 : 1 - stereoCoord c σ b₀ b₁ 2 = 2 * c ^ 2 / (b₀ ^ 2 + b₁ ^ 2 + c ^ 2) := by
    simp only [stereoCoord, Matrix.cons_val]
    field_simp
    ring
  rw [h2]
  constructor
  · simp only [stereoCoord, Matrix.cons_val_zero]
    field_simp
    linear_combination b₀ * hσ
  · simp only [stereoCoord, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp
    linear_combination b₁ * hσ

/-- Every unit vector but the north pole is a value of the map. -/
theorem exists_stereoCoord_eq (hc : c ≠ 0) (hσ : σ ^ 2 = 1) {w : EuclideanSpace ℝ (Fin 3)}
    (hw : ‖w‖ = 1) (h2 : w 2 ≠ 1) : ∃ b₀ b₁ : ℝ, stereoCoord c σ b₀ b₁ = w := by
  have hsum : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq w
    rwa [hw, one_pow, Fin.sum_univ_three, eq_comm] at h
  have hd : 1 - w 2 ≠ 0 := sub_ne_zero.2 (Ne.symm h2)
  refine ⟨σ * c * w 0 / (1 - w 2), σ * c * w 1 / (1 - w 2), ?_⟩
  have hN : (σ * c * w 0 / (1 - w 2)) ^ 2 + (σ * c * w 1 / (1 - w 2)) ^ 2 + c ^ 2
      = 2 * c ^ 2 / (1 - w 2) := by
    field_simp
    linear_combination hsum + (w 0 ^ 2 + w 1 ^ 2) * hσ
  have hM : (σ * c * w 0 / (1 - w 2)) ^ 2 + (σ * c * w 1 / (1 - w 2)) ^ 2 - c ^ 2
      = 2 * c ^ 2 * w 2 / (1 - w 2) := by
    rw [show ∀ x y : ℝ, x + y - c ^ 2 = x + y + c ^ 2 - 2 * c ^ 2 from fun x y => by ring, hN]
    field_simp
    ring
  ext i
  fin_cases i
  · change 2 * σ * c * (σ * c * w 0 / (1 - w 2)) / _ = w 0
    rw [hN]
    field_simp
    linear_combination (w 0) * hσ
  · change 2 * σ * c * (σ * c * w 1 / (1 - w 2)) / _ = w 1
    rw [hN]
    field_simp
    linear_combination (w 1) * hσ
  · change _ / _ = w 2
    rw [hM, hN]
    field_simp

/-! ### The change of variables -/

/-- The map `(b₀, b₁, r) ↦ r w(b)` of which the Jacobian is computed. -/
private noncomputable def cone (c σ : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  y 2 • stereoCoord c σ (y 0) (y 1)

/-- The matrix of the derivative of `cone`. -/
private noncomputable def coneMatrix (c σ : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let N := y 0 ^ 2 + y 1 ^ 2 + c ^ 2
  !![2 * σ * c * y 2 * (N - 2 * y 0 ^ 2) / N ^ 2, -(2 * σ * c * y 2 * (2 * y 0 * y 1)) / N ^ 2,
      2 * σ * c * y 0 / N;
    -(2 * σ * c * y 2 * (2 * y 0 * y 1)) / N ^ 2, 2 * σ * c * y 2 * (N - 2 * y 1 ^ 2) / N ^ 2,
      2 * σ * c * y 1 / N;
    4 * c ^ 2 * y 2 * y 0 / N ^ 2, 4 * c ^ 2 * y 2 * y 1 / N ^ 2, (y 0 ^ 2 + y 1 ^ 2 - c ^ 2) / N]

private noncomputable def coneDeriv (c σ : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (coneMatrix c σ y))

private theorem coneDeriv_apply (y v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    coneDeriv c σ y v i = coneMatrix c σ y i 0 * v 0 + coneMatrix c σ y i 1 * v 1
      + coneMatrix c σ y i 2 * v 2 := by
  rw [coneDeriv, LinearMap.coe_toContinuousLinearMap', Matrix.toLin_apply]
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem det_coneDeriv (hc : c ≠ 0) (hσ : σ ^ 2 = 1) (y : EuclideanSpace ℝ (Fin 3)) :
    (coneDeriv c σ y).det
      = -(4 * c ^ 2 * y 2 ^ 2 / (y 0 ^ 2 + y 1 ^ 2 + c ^ 2) ^ 2) := by
  have hN := (stereo_denom_pos hc (y 0) (y 1)).ne'
  have h : (coneDeriv c σ y).det = (coneMatrix c σ y).det := by
    change LinearMap.det (Matrix.toLin _ _ (coneMatrix c σ y)) = _
    exact LinearMap.det_toLin _ _
  rw [h, Matrix.det_fin_three]
  simp only [coneMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val]
  obtain rfl | rfl : σ = 1 ∨ σ = -1 := sq_eq_one_iff.1 hσ
  all_goals
    field_simp
    ring

private theorem hasFDerivAt_cone (hc : c ≠ 0) (y : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (cone c σ) (coneDeriv c σ y) y := by
  have hN := (stereo_denom_pos hc (y 0) (y 1)).ne'
  have hp : ∀ i : Fin 3, HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) => z i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) y := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hNd := (((hp 0).pow 2).add ((hp 1).pow 2)).add_const (c ^ 2)
  have hNinv := (hasDerivAt_inv hN).comp_hasFDerivAt y hNd
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i
  · change HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) =>
      z 2 * (2 * σ * c * z 0 / (z 0 ^ 2 + z 1 ^ 2 + c ^ 2))) _ y
    have h := (hp 2).mul (((hp 0).const_mul (2 * σ * c)).mul hNinv)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)).congr_fderiv ?_
    · simp [div_eq_mul_inv]
    · ext v
      change _ = coneDeriv c σ y v 0
      rw [coneDeriv_apply]
      simp [coneMatrix]
      field_simp
      ring
  · change HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) =>
      z 2 * (2 * σ * c * z 1 / (z 0 ^ 2 + z 1 ^ 2 + c ^ 2))) _ y
    have h := (hp 2).mul (((hp 1).const_mul (2 * σ * c)).mul hNinv)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)).congr_fderiv ?_
    · simp [div_eq_mul_inv]
    · ext v
      change _ = coneDeriv c σ y v 1
      rw [coneDeriv_apply]
      simp [coneMatrix]
      field_simp
      ring
  · change HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) =>
      z 2 * ((z 0 ^ 2 + z 1 ^ 2 - c ^ 2) / (z 0 ^ 2 + z 1 ^ 2 + c ^ 2))) _ y
    have h := (hp 2).mul ((((( hp 0).pow 2).add ((hp 1).pow 2)).sub_const (c ^ 2)).mul hNinv)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)).congr_fderiv ?_
    · simp [div_eq_mul_inv]
    · ext v
      change _ = coneDeriv c σ y v 2
      rw [coneDeriv_apply]
      simp [coneMatrix]
      field_simp
      ring

private theorem continuous_stereoCoord (hc : c ≠ 0) :
    Continuous fun b : Fin 2 → ℝ => stereoCoord c σ (b 0) (b 1) := by
  refine (PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ).comp (continuous_pi fun i => ?_)
  fin_cases i
  all_goals
    exact Continuous.div (by fun_prop) (by fun_prop) fun b => (stereo_denom_pos hc (b 0) (b 1)).ne'

/-- The points `(b₀, b₁, r)` with `0 < r < 1` and `w(b) ∈ A`. -/
private def coneDomain (c σ : ℝ) (A : Set (EuclideanSpace ℝ (Fin 3))) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | y 2 ∈ Ioo (0 : ℝ) 1 ∧ stereoCoord c σ (y 0) (y 1) ∈ A}

private theorem measurableSet_coneDomain (hc : c ≠ 0) {A : Set (EuclideanSpace ℝ (Fin 3))}
    (hA : MeasurableSet A) : MeasurableSet (coneDomain c σ A) := by
  have hpm : ∀ i : Fin 3, Measurable fun y : EuclideanSpace ℝ (Fin 3) => y i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
  change MeasurableSet ((fun y : EuclideanSpace ℝ (Fin 3) => y 2) ⁻¹' Ioo (0 : ℝ) 1
    ∩ (fun y : EuclideanSpace ℝ (Fin 3) => stereoCoord c σ (y 0) (y 1)) ⁻¹' A)
  refine (hpm 2 measurableSet_Ioo).inter ?_
  have hp : Measurable fun y : EuclideanSpace ℝ (Fin 3) => ![y 0, y 1] :=
    measurable_pi_iff.2 fun i => by
      fin_cases i
      · exact hpm 0
      · exact hpm 1
  exact ((continuous_stereoCoord hc).measurable.comp hp) hA

private theorem injOn_cone (hc : c ≠ 0) (hσ : σ ^ 2 = 1) (A : Set (EuclideanSpace ℝ (Fin 3))) :
    InjOn (cone c σ) (coneDomain c σ A) := by
  intro y hy z hz h
  have hn : ∀ y ∈ coneDomain c σ A, ‖cone c σ y‖ = y 2 := fun y hy => by
    rw [cone, norm_smul, norm_stereoCoord hc hσ, mul_one, Real.norm_of_nonneg hy.1.1.le]
  have h2 : y 2 = z 2 := by rw [← hn y hy, ← hn z hz, h]
  have hw' : stereoCoord c σ (y 0) (y 1) = stereoCoord c σ (z 0) (z 1) := by
    rw [cone, cone, ← h2] at h
    exact smul_right_injective _ hy.1.1.ne' h
  have e1 := stereoCoord_inverse hc hσ (y 0) (y 1)
  have e2 := stereoCoord_inverse hc hσ (z 0) (z 1)
  rw [hw'] at e1
  ext i
  fin_cases i
  · exact e1.1.symm.trans e2.1
  · exact e1.2.symm.trans e2.2
  · exact h2

/-- The cone over a set `A` of directions is the image of `coneDomain`, up to the axis through the
north pole, which has no volume. -/
private theorem volume_smul_eq_volume_image_cone (hc : c ≠ 0) (hσ : σ ^ 2 = 1)
    {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : A ⊆ sphere 0 1) :
    volume (Ioo (0 : ℝ) 1 • A) = volume (cone c σ '' coneDomain c σ A) := by
  have hsub : cone c σ '' coneDomain c σ A ⊆ Ioo (0 : ℝ) 1 • A := by
    rintro _ ⟨y, hy, rfl⟩
    exact Set.smul_mem_smul hy.1 hy.2
  have hdiff : Ioo (0 : ℝ) 1 • A \ cone c σ '' coneDomain c σ A
      ⊆ (Submodule.span ℝ {(EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))} :
        Set (EuclideanSpace ℝ (Fin 3))) := by
    rintro x ⟨hx, hnx⟩
    obtain ⟨r, hr, w, hwA, rfl⟩ := hx
    have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 (hA hwA)
    by_cases h2 : w 2 = 1
    · have hsum := EuclideanSpace.real_norm_sq_eq w
      rw [hw1, one_pow, Fin.sum_univ_three, h2] at hsum
      have h0 : w 0 = 0 := by
        nlinarith [sq_nonneg (w 0),
          sq_nonneg (w 1)]
      have h1 : w 1 = 0 := by
        nlinarith [sq_nonneg (w 0),
          sq_nonneg (w 1)]
      have hwe : w = EuclideanSpace.single 2 1 := by
        ext i
        fin_cases i <;> simp [h0, h1, h2]
      refine Submodule.smul_mem _ r ?_
      rw [hwe]
      exact Submodule.mem_span_singleton_self _
    · obtain ⟨b₀, b₁, hb⟩ := exists_stereoCoord_eq hc hσ hw1 h2
      refine (hnx ⟨WithLp.toLp 2 ![b₀, b₁, r], ⟨hr, ?_⟩, ?_⟩).elim
      · change stereoCoord c σ b₀ b₁ ∈ A
        rw [hb]
        exact hwA
      · change r • stereoCoord c σ b₀ b₁ = _
        rw [hb]
  have hnull : volume (Submodule.span ℝ
      {(EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))} :
        Set (EuclideanSpace ℝ (Fin 3))) = 0 := by
    refine Measure.addHaar_submodule _ _ fun h => ?_
    have h0 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))
        ∈ Submodule.span ℝ {(EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))} := by
      rw [h]
      trivial
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 h0
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) ht
    simp at this
  exact le_antisymm
    ((measure_le_inter_add_sdiff volume _ (cone c σ '' coneDomain c σ A)).trans (by
      rw [measure_mono_null hdiff hnull, add_zero]
      exact measure_mono inter_subset_right))
    (measure_mono hsub)

/-- The integral of the Jacobian over `coneDomain` factorizes: `∫₀¹ r² dr = 1/3`. -/
private theorem lintegral_det_coneDeriv (hc : c ≠ 0) (hσ : σ ^ 2 = 1)
    {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : MeasurableSet A) :
    ∫⁻ y in coneDomain c σ A, ENNReal.ofReal |(coneDeriv c σ y).det|
      = ENNReal.ofReal (1 / 3)
        * ∫⁻ b in {b : Fin 2 → ℝ | stereoCoord c σ (b 0) (b 1) ∈ A},
          ENNReal.ofReal (4 * c ^ 2 / (b 0 ^ 2 + b 1 ^ 2 + c ^ 2) ^ 2) := by
  set S : Set (Fin 2 → ℝ) := {b | stereoCoord c σ (b 0) (b 1) ∈ A} with hS
  -- Fubini
  set g : ℝ × (Fin 2 → ℝ) → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (p.1 ^ 2) * ENNReal.ofReal (4 * c ^ 2 / (p.2 0 ^ 2 + p.2 1 ^ 2 + c ^ 2) ^ 2)
    with hg
  have hmp : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin 3) =>
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2 (WithLp.ofLp y)) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).comp
      (PiLp.volume_preserving_ofLp (Fin 3))
  have hemb : MeasurableEmbedding (fun y : EuclideanSpace ℝ (Fin 3) =>
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2 (WithLp.ofLp y)) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).measurableEmbedding.comp
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
  have hpre : (fun y : EuclideanSpace ℝ (Fin 3) =>
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2 (WithLp.ofLp y)) ⁻¹'
        (Ioo (0 : ℝ) 1 ×ˢ S) = coneDomain c σ A := rfl
  have hfub : ∫⁻ y in coneDomain c σ A, ENNReal.ofReal |(coneDeriv c σ y).det|
      = ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ S, g p := by
    rw [← hmp.setLIntegral_comp_preimage_emb hemb, hpre]
    refine setLIntegral_congr_fun (measurableSet_coneDomain hc hA) fun y _ => ?_
    change _ = ENNReal.ofReal (y 2 ^ 2)
      * ENNReal.ofReal (4 * c ^ 2 / (y 0 ^ 2 + y 1 ^ 2 + c ^ 2) ^ 2)
    rw [det_coneDeriv hc hσ, abs_neg, abs_of_nonneg (by positivity),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    ring
  have hr : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 2) = ENNReal.ofReal (1 / 3) := by
    have hint : IntegrableOn (fun r : ℝ => r ^ 2) (Ioo 0 1) :=
      ((continuous_pow 2).integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun r => sq_nonneg r), ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    norm_num
  have hprod : ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ S, g p
      = ENNReal.ofReal (1 / 3)
        * ∫⁻ b in S, ENNReal.ofReal (4 * c ^ 2 / (b 0 ^ 2 + b 1 ^ 2 + c ^ 2) ^ 2) := by
    rw [← hr, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact lintegral_prod_mul (f := fun r : ℝ => ENNReal.ofReal (r ^ 2))
      (g := fun b : Fin 2 → ℝ =>
        ENNReal.ofReal (4 * c ^ 2 / (b 0 ^ 2 + b 1 ^ 2 + c ^ 2) ^ 2))
      (by fun_prop) (by fun_prop)
  rw [hfub, hprod]

/-- **The surface measure in stereographic coordinates**: the area of a set `A` of directions is
the integral of `4 c²/(|b|² + c²)²` over the points `b` of the plane with `w(b) ∈ A`. -/
theorem toSphere_eq_lintegral_stereo (hc : c ≠ 0) (hσ : σ ^ 2 = 1)
    {A : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} (hA : MeasurableSet A) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere A
      = ∫⁻ b in {b : Fin 2 → ℝ | stereoCoord c σ (b 0) (b 1) ∈ (↑) '' A},
          ENNReal.ofReal (4 * c ^ 2 / (b 0 ^ 2 + b 1 ^ 2 + c ^ 2) ^ 2) := by
  set A' : Set (EuclideanSpace ℝ (Fin 3)) := (↑) '' A with hA'
  have hA'm : MeasurableSet A' :=
    (MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet).measurableSet_image.2 hA
  have hA's : A' ⊆ sphere 0 1 := Subtype.coe_image_subset _ _
  have hcv := lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := volume)
    (measurableSet_coneDomain (σ := σ) hc hA'm) (f := cone c σ) (f' := coneDeriv c σ)
    (fun y _ => (hasFDerivAt_cone hc y).hasFDerivWithinAt) (injOn_cone hc hσ A') (fun _ => 1)
  simp only [setLIntegral_one, mul_one] at hcv
  rw [Measure.toSphere_apply' _ hA, ← hA', volume_smul_eq_volume_image_cone hc hσ hA's, hcv,
    lintegral_det_coneDeriv hc hσ hA'm, ← mul_assoc]
  have h3 : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞) * ENNReal.ofReal (1 / 3) = 1 := by
    rw [finrank_euclideanSpace_fin, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    norm_num
  rw [h3, one_mul]

end PhysicsMath.ClassicalMechanics.Scattering
