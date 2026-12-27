module

public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import PhysicsMath.ClassicalMechanics.Scattering.Asymptotics
public import PhysicsMath.ClassicalMechanics.Scattering.InverseStereographic

/-!
# The cross-section and Rutherford's formula

A uniform beam of particles with the velocity `V n` falls on a centre of force. Each particle is
labelled by its impact vector `b` in the plane `n^⊥`, and `out b` is the direction in which it
leaves. The **differential cross-section** is the measure on the unit sphere of directions that
assigns to a set `A` of directions the area of the set of impact vectors with `out b ∈ A`.

For the potential energy `κ/r`, `κ ≠ 0` of either sign, and the energy `E = m V²/2`,

`dσ = (κ/(4E))² / sin⁴(θ/2) dΩ`

(**Rutherford's formula**), where `θ` is the angle between `n` and the outgoing direction and `dΩ`
is the surface measure of the unit sphere (`volume.toSphere`, total mass `4π`). The formula does
not depend on the sign of `κ`. Particles are deflected by more than `θ₀` exactly if `‖b‖` is
smaller than `c cot(θ₀/2)` with `c = |κ|/(2E)`; the total cross-section is infinite.

## Physical assumptions
- The principle of stationary action, `IsStationary` (from `Lagrangian/Postulates.lean`).

The system itself is an input: a particle of mass `m` in the potential `-k/‖x‖` (`κ = -k`) with a
fixed centre, and a beam of uniform density. No screening of the charge by electrons, no quantum
mechanics (whose result for a pure Coulomb potential happens to be the same), no recoil (see
`Scattering/TwoBody.lean`), no radiation, no multiple scattering.

## Main results
- `crossSection`: the cross-section of a map from impact vectors to directions
- `toSphere_eq_map_outSphere`: the area of a set of directions in terms of impact vectors
- `crossSection_outSphere`, `rutherford`: Rutherford's formula
- `crossSection_outSphere_gt_angle`, `crossSection_outSphere_univ`: large angles and the total
  cross-section

## References
- E. Rutherford, *The scattering of α and β particles by matter and the structure of the atom*,
  Phil. Mag. 21, 669 (1911)
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §18, §19
-/

@[expose] public section

open Real MeasureTheory Set Metric Filter
open scoped ENNReal InnerProductSpace Topology Pointwise

namespace PhysicsMath.ClassicalMechanics.Scattering

open Newtonian Lagrangian Kepler

/-- Three-dimensional Euclidean space. -/
local notation "Space" => EuclideanSpace ℝ (Fin 3)

/-- The **cross-section** of the map `out` from impact vectors in the plane `n^⊥` to outgoing
directions: `σ(A)` is the area of the set of impact vectors `b` with `out b ∈ A`. -/
noncomputable def crossSection (n : Space) (out : (ℝ ∙ n)ᗮ → sphere (0 : Space) 1) :
    Measure (sphere (0 : Space) 1) :=
  (volume : Measure (ℝ ∙ n)ᗮ).map out

/-- `σ(A)` is the area of `{b | out b ∈ A}`. -/
theorem crossSection_apply {n : Space} {out : (ℝ ∙ n)ᗮ → sphere (0 : Space) 1}
    (hout : Measurable out) {A : Set (sphere (0 : Space) 1)} (hA : MeasurableSet A) :
    crossSection n out A = volume (out ⁻¹' A) :=
  Measure.map_apply hout hA

variable {n : Space} {c σ : ℝ}

theorem inner_plane (b : (ℝ ∙ n)ᗮ) : ⟪n, (b : Space)⟫_ℝ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.1 b.2

/-- The outgoing direction of the inverse-square force as a point of the unit sphere. -/
noncomputable def outSphere (n : Space) (c σ : ℝ) (hn : ‖n‖ = 1) (hc : c ≠ 0) (hσ : σ ^ 2 = 1)
    (b : (ℝ ∙ n)ᗮ) : sphere (0 : Space) 1 :=
  ⟨outDirection n c σ (b : Space), mem_sphere_zero_iff_norm.2
    (norm_outDirection hn (inner_plane b) hc hσ)⟩

theorem continuous_outSphere (hn : ‖n‖ = 1) (hc : c ≠ 0) (hσ : σ ^ 2 = 1) :
    Continuous (outSphere n c σ hn hc hσ) := by
  refine Continuous.subtype_mk ?_ _
  unfold outDirection
  have hb : Continuous fun b : (ℝ ∙ n)ᗮ => (b : Space) := continuous_subtypeVal
  refine ((hb.norm.pow 2).add continuous_const |>.inv₀ fun b => ?_).smul
    ((((hb.norm.pow 2).sub continuous_const).smul continuous_const).add (hb.const_smul (2 * σ * c)))
  exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity : 0 < c ^ 2)).ne'

/-- **The surface measure of the sphere in terms of impact vectors**: the area of a set `A` of
directions is the integral of `4 c²/(‖b‖² + c²)²` over the impact vectors scattered into `A`. -/
theorem toSphere_eq_lintegral_outSphere (hn : ‖n‖ = 1) (hc : 0 < c) (hσ : σ ^ 2 = 1)
    {A : Set (sphere (0 : Space) 1)} (hA : MeasurableSet A) :
    (volume : Measure Space).toSphere A
      = ∫⁻ b in outSphere n c σ hn hc.ne' hσ ⁻¹' A,
          ENNReal.ofReal (4 * c ^ 2 / (‖(b : Space)‖ ^ 2 + c ^ 2) ^ 2) := by
  -- an orthonormal basis with `n` as the third vector
  obtain ⟨B, hB⟩ : ∃ B : OrthonormalBasis (Fin 3) ℝ Space, ∀ i ∈ ({2} : Set (Fin 3)), B i = n := by
    refine Orthonormal.exists_orthonormalBasis_extension_of_card_eq (by simp)
      (v := fun _ => n) ⟨fun i => hn, fun i j hij => absurd ?_ hij⟩
    exact Subtype.ext (i.2.trans j.2.symm)
  have hB2 : B 2 = n := hB 2 rfl
  -- the basis of the plane
  have hmem : ∀ i : Fin 2, B i.castSucc ∈ (ℝ ∙ n)ᗮ := fun i => by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← hB2]
    refine B.orthonormal.inner_eq_zero fun h => ?_
    exact (Fin.castSucc_lt_last i).ne (h.symm.trans (by rfl))
  set v : Fin 2 → (ℝ ∙ n)ᗮ := fun i => ⟨B i.castSucc, hmem i⟩ with hv
  have hon : Orthonormal ℝ v := by
    refine ⟨fun i => B.orthonormal.1 _, fun i j hij => ?_⟩
    exact B.orthonormal.2 (fun h => hij (Fin.castSucc_injective 2 h))
  have hfr : Module.finrank ℝ (ℝ ∙ n)ᗮ = 2 := by
    have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ n)
    have hn0 : n ≠ 0 := by
      rw [← norm_ne_zero_iff, hn]
      exact one_ne_zero
    rw [finrank_span_singleton hn0, finrank_euclideanSpace_fin] at h
    omega
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range v) :=
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank (by rw [hfr, Fintype.card_fin])).ge
  set B' := OrthonormalBasis.mk hon hspan with hB'
  set p : (Fin 2 → ℝ) → (ℝ ∙ n)ᗮ := fun b => B'.repr.symm (WithLp.toLp 2 b) with hp
  have hpmp : MeasurePreserving p :=
    B'.measurePreserving_repr_symm.comp (PiLp.volume_preserving_toLp (Fin 2))
  have hpemb : MeasurableEmbedding p :=
    B'.repr.symm.toHomeomorph.measurableEmbedding.comp
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding
  have hpv : ∀ b : Fin 2 → ℝ, (p b : Space) = b 0 • B 0 + b 1 • B 1 := fun b => by
    have h : p b = b 0 • v 0 + b 1 • v 1 := by
      change B'.repr.symm (WithLp.toLp 2 b) = _
      rw [← B'.sum_repr_symm, Fin.sum_univ_two, hB', OrthonormalBasis.coe_mk]
    rw [h]
    rfl
  have hpn : ∀ b : Fin 2 → ℝ, ‖(p b : Space)‖ ^ 2 = b 0 ^ 2 + b 1 ^ 2 := fun b => by
    have : ‖(p b : Space)‖ = ‖WithLp.toLp 2 b‖ := by
      change ‖p b‖ = _
      exact B'.repr.symm.norm_map _
    rw [this, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  -- the set of directions in the coordinates of `B`
  set j : sphere (0 : Space) 1 → sphere (0 : Space) 1 := fun w =>
    ⟨B.repr.symm w, mem_sphere_zero_iff_norm.2 (by
      rw [LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere w])⟩ with hj
  have hjm : Measurable j :=
    ((B.repr.symm.continuous.comp continuous_subtypeVal).subtype_mk _).measurable
  set A' := j ⁻¹' A with hA'
  have himg : ((↑) : sphere (0 : Space) 1 → Space) '' A'
      = B.repr '' (((↑) : sphere (0 : Space) 1 → Space) '' A) := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨_, ⟨j w, hw, rfl⟩, by simp [hj]⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨⟨B.repr w, mem_sphere_zero_iff_norm.2 (by
        rw [LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere w])⟩, ?_, rfl⟩
      change j _ ∈ A
      have : j ⟨B.repr w, mem_sphere_zero_iff_norm.2 (by
          rw [LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere w])⟩ = w :=
        Subtype.ext (B.repr.symm_apply_apply _)
      rwa [this]
  have hrot : (volume : Measure Space).toSphere A = (volume : Measure Space).toSphere A' := by
    rw [Measure.toSphere_apply' _ hA, Measure.toSphere_apply' _ (hjm hA), ← hA', himg]
    congr 1
    have hsm : Ioo (0 : ℝ) 1 • B.repr '' (((↑) : sphere (0 : Space) 1 → Space) '' A)
        = B.repr '' (Ioo (0 : ℝ) 1 • ((↑) : sphere (0 : Space) 1 → Space) '' A) :=
      by
        ext x
        constructor
        · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
          exact ⟨r • y, Set.smul_mem_smul hr hy, map_smul B.repr r y⟩
        · rintro ⟨_, ⟨r, hr, y, hy, rfl⟩, rfl⟩
          exact ⟨r, hr, _, ⟨y, hy, rfl⟩, (map_smul B.repr r y).symm⟩
    rw [hsm, B.repr.image_eq_preimage_symm]
    exact (B.repr.symm.measurePreserving.measure_preimage_emb
      B.repr.symm.toHomeomorph.measurableEmbedding _).symm
  have hdir : ∀ b : Fin 2 → ℝ, outDirection n c σ (p b : Space)
      = B.repr.symm (stereoCoord c σ (b 0) (b 1)) := fun b => by
    have hN := (stereo_denom_pos hc (b 0) (b 1)).ne'
    rw [outDirection, hpn, ← B.sum_repr_symm, Fin.sum_univ_three, hB2, hpv]
    change _ = (2 * σ * c * b 0 / (b 0 ^ 2 + b 1 ^ 2 + c ^ 2)) • B 0
      + (2 * σ * c * b 1 / (b 0 ^ 2 + b 1 ^ 2 + c ^ 2)) • B 1
      + ((b 0 ^ 2 + b 1 ^ 2 - c ^ 2) / (b 0 ^ 2 + b 1 ^ 2 + c ^ 2)) • n
    match_scalars <;> field_simp
  have hset : p ⁻¹' (outSphere n c σ hn hc.ne' hσ ⁻¹' A)
      = {b : Fin 2 → ℝ | stereoCoord c σ (b 0) (b 1) ∈ (↑) '' A'} := by
    ext b
    have h : outSphere n c σ hn hc.ne' hσ (p b)
        = j ⟨stereoCoord c σ (b 0) (b 1),
            mem_sphere_zero_iff_norm.2 (norm_stereoCoord hc hσ _ _)⟩ :=
      Subtype.ext (hdir b)
    constructor
    · intro hb
      refine ⟨⟨stereoCoord c σ (b 0) (b 1), mem_sphere_zero_iff_norm.2
        (norm_stereoCoord hc hσ _ _)⟩, ?_, rfl⟩
      change j _ ∈ A
      rwa [← h]
    · rintro ⟨w, hw, hwb⟩
      change outSphere n c σ hn hc.ne' hσ (p b) ∈ A
      rw [h]
      have : w = ⟨stereoCoord c σ (b 0) (b 1), mem_sphere_zero_iff_norm.2
          (norm_stereoCoord hc hσ _ _)⟩ := Subtype.ext hwb
      rwa [← this]
  rw [hrot, toSphere_eq_lintegral_stereo hc hσ (hjm hA), ← hA', ← hset,
    ← hpmp.setLIntegral_comp_preimage_emb hpemb]
  simp only [hpn]

/-- The surface measure of the sphere is the image of the area on the plane of impact vectors with
the density `4 c²/(‖b‖² + c²)²`. -/
theorem toSphere_eq_map_outSphere (hn : ‖n‖ = 1) (hc : 0 < c) (hσ : σ ^ 2 = 1) :
    (volume : Measure Space).toSphere
      = ((volume : Measure (ℝ ∙ n)ᗮ).withDensity fun b =>
          ENNReal.ofReal (4 * c ^ 2 / (‖(b : Space)‖ ^ 2 + c ^ 2) ^ 2)).map
        (outSphere n c σ hn hc.ne' hσ) := by
  have hm := (continuous_outSphere hn hc.ne' hσ).measurable
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply hm hA, withDensity_apply _ (hm hA),
    toSphere_eq_lintegral_outSphere hn hc hσ hA]

/-- **Rutherford's formula** for the map of the inverse-square force: the cross-section has the
density `(c/2)²/sin⁴(θ/2)` with respect to the surface measure of the sphere, where `θ` is the
scattering angle and `c = |κ|/(2E)`. -/
theorem crossSection_outSphere (hn : ‖n‖ = 1) (hc : 0 < c) (hσ : σ ^ 2 = 1) :
    crossSection n (outSphere n c σ hn hc.ne' hσ)
      = (volume : Measure Space).toSphere.withDensity fun w =>
          ENNReal.ofReal ((c / 2) ^ 2 / sin (InnerProductGeometry.angle n (w : Space) / 2) ^ 4)
          := by
  set out := outSphere n c σ hn hc.ne' hσ with hout
  set J : (ℝ ∙ n)ᗮ → ℝ≥0∞ := fun b =>
    ENNReal.ofReal (4 * c ^ 2 / (‖(b : Space)‖ ^ 2 + c ^ 2) ^ 2) with hJ
  set g : sphere (0 : Space) 1 → ℝ≥0∞ := fun w =>
    ENNReal.ofReal ((c / 2) ^ 2 / sin (InnerProductGeometry.angle n (w : Space) / 2) ^ 4) with hg
  have hm : Measurable out := (continuous_outSphere hn hc.ne' hσ).measurable
  have hsin : ∀ w : sphere (0 : Space) 1,
      sin (InnerProductGeometry.angle n (w : Space) / 2) ^ 4
        = ((1 - ⟪n, (w : Space)⟫_ℝ) / 2) ^ 2 := by
    intro w
    have h2 : sin (InnerProductGeometry.angle n (w : Space) / 2) ^ 2
        = (1 - ⟪n, (w : Space)⟫_ℝ) / 2 := by
      rw [sin_sq_eq_half_sub, mul_div_cancel₀ _ (two_ne_zero' ℝ), InnerProductGeometry.cos_angle,
        hn, norm_eq_of_mem_sphere w, one_mul, div_one]
      ring
    rw [show 4 = 2 * 2 from rfl, pow_mul, h2]
  have hgm : Measurable g := by
    refine ENNReal.measurable_ofReal.comp ?_
    simp only [hsin]
    exact measurable_const.div (((measurable_const.sub
      (continuous_const.inner continuous_subtypeVal).measurable).div_const 2).pow_const 2)
  have hJm : Measurable J := by
    refine ENNReal.measurable_ofReal.comp (measurable_const.div ?_)
    exact ((measurable_subtypeVal.norm.pow_const 2).add_const _).pow_const 2
  have hJg : J * (g ∘ out) = 1 := by
    funext b
    have hpos : 0 < ‖(b : Space)‖ ^ 2 + c ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hc 2)
    have hin : ⟪n, ((out b : sphere (0 : Space) 1) : Space)⟫_ℝ
        = (‖(b : Space)‖ ^ 2 - c ^ 2) / (‖(b : Space)‖ ^ 2 + c ^ 2) :=
      inner_outDirection hn (inner_plane b)
    have h1 : (1 - ⟪n, ((out b : sphere (0 : Space) 1) : Space)⟫_ℝ) / 2
        = c ^ 2 / (‖(b : Space)‖ ^ 2 + c ^ 2) := by
      rw [hin]
      field_simp
      ring
    change J b * g (out b) = 1
    simp only [hJ, hg]
    rw [hsin, h1, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    congr 1
    have := hc.ne'
    have := hpos.ne'
    field_simp
    ring
  have hmap : ∀ (ν : Measure (ℝ ∙ n)ᗮ), (ν.map out).withDensity g
      = (ν.withDensity (g ∘ out)).map out := by
    intro ν
    refine Measure.ext fun A hA => ?_
    rw [withDensity_apply _ hA, Measure.map_apply hm hA, withDensity_apply _ (hm hA),
      setLIntegral_map hA hgm hm]
    rfl
  rw [toSphere_eq_map_outSphere hn hc hσ, ← hout, ← hJ, hmap,
    ← withDensity_mul _ hJm (hgm.comp hm), hJg, withDensity_one, crossSection]

/-- The impact vectors that are scattered by more than `θ₀` form the disc of the radius
`c cot(θ₀/2)`. -/
theorem outSphere_preimage_gt_angle (hn : ‖n‖ = 1) (hc : 0 < c) (hσ : σ ^ 2 = 1) {θ₀ : ℝ}
    (h0 : 0 < θ₀) (hπ : θ₀ < π) :
    outSphere n c σ hn hc.ne' hσ ⁻¹'
        {w | θ₀ < InnerProductGeometry.angle n (w : Space)}
      = ball (0 : (ℝ ∙ n)ᗮ) (c / tan (θ₀ / 2)) := by
  have htan : 0 < tan (θ₀ / 2) := tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  ext b
  change θ₀ < InnerProductGeometry.angle n (outDirection n c σ (b : Space))
    ↔ b ∈ ball (0 : (ℝ ∙ n)ᗮ) (c / tan (θ₀ / 2))
  rw [mem_ball_zero_iff, ← Submodule.norm_coe]
  by_cases hb : (b : Space) = 0
  · have h : outDirection n c σ (b : Space) = -n := by
      rw [outDirection, hb, norm_zero, smul_zero, add_zero, smul_smul, zero_pow two_ne_zero,
        zero_sub, zero_add, mul_neg, inv_mul_cancel₀ (pow_ne_zero 2 hc.ne'), neg_one_smul]
    have hn0 : n ≠ 0 := by
      rw [← norm_ne_zero_iff, hn]
      exact one_ne_zero
    rw [h, InnerProductGeometry.angle_self_neg_of_ne_zero hn0, hb, norm_zero]
    exact iff_of_true hπ (div_pos hc htan)
  have hb0 : 0 < ‖(b : Space)‖ := norm_pos_iff.2 hb
  rw [angle_outDirection hn (inner_plane b) hc hσ hb]
  have hθ : θ₀ = 2 * arctan (tan (θ₀ / 2)) := by
    rw [arctan_tan (by linarith [pi_pos]) (by linarith)]
    ring
  conv_lhs => arg 1; rw [hθ]
  rw [mul_lt_mul_iff_right₀ two_pos, arctan_lt_arctan_iff, lt_div_iff₀ hb0, lt_div_iff₀ htan,
    mul_comm]

/-- **Large scattering angles**: the area of the beam that is deflected by more than `θ₀` is
`π c² cot²(θ₀/2)`, with `c = |κ|/(2E)`. -/
theorem crossSection_outSphere_gt_angle (hn : ‖n‖ = 1) (hc : 0 < c) (hσ : σ ^ 2 = 1) {θ₀ : ℝ}
    (h0 : 0 < θ₀) (hπ : θ₀ < π) :
    crossSection n (outSphere n c σ hn hc.ne' hσ)
        {w | θ₀ < InnerProductGeometry.angle n (w : Space)}
      = ENNReal.ofReal (π * (c / tan (θ₀ / 2)) ^ 2) := by
  have hcont : Continuous fun w : sphere (0 : Space) 1 =>
      InnerProductGeometry.angle n (w : Space) := by
    have h : ∀ w : sphere (0 : Space) 1,
        InnerProductGeometry.angle n (w : Space) = arccos ⟪n, (w : Space)⟫_ℝ := fun w => by
      rw [InnerProductGeometry.angle, hn, norm_eq_of_mem_sphere w, one_mul, div_one]
    simp only [h]
    exact continuous_arccos.comp (continuous_const.inner continuous_subtypeVal)
  have htan : 0 < tan (θ₀ / 2) := tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hfr : Module.finrank ℝ (ℝ ∙ n)ᗮ = 2 * 1 := by
    have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ n)
    have hn0 : n ≠ 0 := by
      rw [← norm_ne_zero_iff, hn]
      exact one_ne_zero
    rw [finrank_span_singleton hn0, finrank_euclideanSpace_fin] at h
    omega
  have : Nontrivial (ℝ ∙ n)ᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rw [crossSection_apply (continuous_outSphere hn hc.ne' hσ).measurable
    (isOpen_lt continuous_const hcont).measurableSet, outSphere_preimage_gt_angle hn hc hσ h0 hπ,
    InnerProductSpace.volume_ball_of_dim_even hfr, hfr, ← ENNReal.ofReal_pow (div_pos hc htan).le,
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  norm_num [Nat.factorial]
  ring

/-- **The total cross-section is infinite**: the `1/r` potential deflects particles at every
distance. -/
theorem crossSection_outSphere_univ (hn : ‖n‖ = 1) (hc : c ≠ 0) (hσ : σ ^ 2 = 1) :
    crossSection n (outSphere n c σ hn hc hσ) univ = ⊤ := by
  have hfr : Module.finrank ℝ (ℝ ∙ n)ᗮ = 2 := by
    have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ n)
    have hn0 : n ≠ 0 := by
      rw [← norm_ne_zero_iff, hn]
      exact one_ne_zero
    rw [finrank_span_singleton hn0, finrank_euclideanSpace_fin] at h
    omega
  have : Nontrivial (ℝ ∙ n)ᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rw [crossSection_apply (continuous_outSphere hn hc hσ).measurable MeasurableSet.univ,
    preimage_univ]
  exact measure_univ_of_isAddLeftInvariant _

/-! ### Rutherford's formula for the motions -/

variable {m k V : ℝ} {hm : 0 < m}

/-- Every map `out` that gives the outgoing direction of the motions agrees with the inverse
stereographic projection at every `b ≠ 0`. -/
theorem out_eq_outSphere (hn : ‖n‖ = 1) (hm0 : 0 < m) (hk : k ≠ 0) (hV : 0 < V)
    (hc : halfAxis m k (V • n) ≠ 0) (out : (ℝ ∙ n)ᗮ → sphere (0 : Space) 1)
    (hout : ∀ b : (ℝ ∙ n)ᗮ, b ≠ 0 → ∀ x : ℝ → Space,
      IsStationary (keplerLagrangian Space m k hm) x → HasIncomingData x (V • n) b →
      Tendsto (deriv x) atTop (𝓝 (V • (out b : Space))))
    (b : (ℝ ∙ n)ᗮ) (hb : b ≠ 0) :
    out b = outSphere n (halfAxis m k (V • n)) (potentialSign k) hn hc (potentialSign_sq k) b := by
  have hn0 : n ≠ 0 := by
    rw [← norm_ne_zero_iff, hn]
    exact one_ne_zero
  have hv : V • n ≠ 0 := smul_ne_zero hV.ne' hn0
  have hb' : (b : Space) ≠ 0 := fun h => hb (Subtype.ext h)
  have hvb : ⟪V • n, (b : Space)⟫_ℝ = 0 := by
    rw [real_inner_smul_left, inner_plane, mul_zero]
  have hnorm : ‖V • n‖ = V := by
    rw [norm_smul, hn, mul_one, Real.norm_of_nonneg hV.le]
  obtain ⟨hx, hd⟩ := exists_isStationary_incoming (hm := hm) hk hv hb' hvb
  have h1 := hout b hb _ hx hd
  have h2 := tendsto_deriv_atTop_of_incoming hm0 hk hv hb' hvb hx hd
  rw [hnorm, inv_smul_smul₀ hV.ne'] at h2
  exact Subtype.ext (smul_right_injective Space hV.ne' (tendsto_nhds_unique h1 h2))

/-- **Rutherford's formula**. A beam with the velocity `V n` falls on the centre of the potential
`κ/r`, `κ = -k ≠ 0`. Let `out b` be the direction in which the particles with the impact vector `b`
leave, that is, the direction of the velocity at late times of every motion with these incoming
data. Then, with `E = m V²/2`, the cross-section is
`dσ = (κ/(4E))²/sin⁴(θ/2) dΩ`, for both signs of `κ`. -/
theorem rutherford (hn : ‖n‖ = 1) (hm0 : 0 < m) (hk : k ≠ 0) (hV : 0 < V)
    (out : (ℝ ∙ n)ᗮ → sphere (0 : Space) 1)
    (hout : ∀ b : (ℝ ∙ n)ᗮ, b ≠ 0 → ∀ x : ℝ → Space,
      IsStationary (keplerLagrangian Space m k hm) x → HasIncomingData x (V • n) b →
      Tendsto (deriv x) atTop (𝓝 (V • (out b : Space)))) :
    crossSection n out = (volume : Measure Space).toSphere.withDensity fun w =>
      ENNReal.ofReal ((k / (4 * (m * V ^ 2 / 2))) ^ 2
        / sin (InnerProductGeometry.angle n (w : Space) / 2) ^ 4) := by
  have hn0 : n ≠ 0 := by
    rw [← norm_ne_zero_iff, hn]
    exact one_ne_zero
  have hnorm : ‖V • n‖ = V := by
    rw [norm_smul, hn, mul_one, Real.norm_of_nonneg hV.le]
  have hc : 0 < halfAxis m k (V • n) := halfAxis_pos hm0 hk (smul_ne_zero hV.ne' hn0)
  have hfr : Module.finrank ℝ (ℝ ∙ n)ᗮ = 2 := by
    have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ n)
    rw [finrank_span_singleton hn0, finrank_euclideanSpace_fin] at h
    omega
  have : Nontrivial (ℝ ∙ n)ᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hae : out =ᵐ[volume]
      outSphere n (halfAxis m k (V • n)) (potentialSign k) hn hc.ne' (potentialSign_sq k) := by
    refine (measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : (ℝ ∙ n)ᗮ))).mono fun b hb => ?_
    exact out_eq_outSphere hn hm0 hk hV hc.ne' out hout b hb
  have h : (k / (4 * (m * V ^ 2 / 2))) ^ 2 = (halfAxis m k (V • n) / 2) ^ 2 := by
    have e1 : halfAxis m k (V • n) / 2 = |k| / (4 * (m * V ^ 2 / 2)) := by
      rw [halfAxis, hnorm]
      ring
    rw [e1, div_pow, div_pow, sq_abs]
  rw [h, ← crossSection_outSphere hn hc (potentialSign_sq k), crossSection, crossSection]
  exact Measure.map_congr hae

end PhysicsMath.ClassicalMechanics.Scattering
