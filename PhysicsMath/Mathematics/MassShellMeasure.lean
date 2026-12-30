module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import PhysicsMath.Mathematics.ThreeMomentumPhaseSpace

/-!
# The measure `d³p/E` on the mass shell is invariant

With `E(p) = √(|p|² + m²)`, the measure `d³p/E(p)` on `ℝ³` does not change under a boost
`p₃ ↦ cosh φ p₃ + sinh φ E(p)` nor under a rotation. Every mass `m` is allowed, also `m = 0`.

## Main definitions
- `shellBoost m φ`: the boost along the third axis, on momenta

## Main results
- `shellEnergy_norm_shellBoost`: the energy of the boosted momentum
- `lintegral_shellBoost`: `∫ f(Λp) d³p/E(p) = ∫ f(q) d³q/E(q)` for the boost
- `lintegral_shellRotation`: the same for a rotation
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open MeasureTheory Set Real
open scoped ENNReal

/-- The momentum of a particle of mass `m` after a boost with rapidity `φ` along the third axis:
`p₃ ↦ cosh φ p₃ + sinh φ E`. -/
noncomputable def shellBoost (m φ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  p + ((cosh φ - 1) * p 2 + sinh φ * shellEnergy m ‖p‖) • EuclideanSpace.single 2 1

private theorem norm_sq_fin_three (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [norm_eq_abs, sq_abs]

private theorem shellEnergy_norm_sq (m : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    shellEnergy m ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + m ^ 2 := by
  rw [shellEnergy_sq, norm_sq_fin_three]

private theorem abs_third_le_shellEnergy (m : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    |p 2| ≤ shellEnergy m ‖p‖ := by
  refine abs_le_of_sq_le_sq ?_ (shellEnergy_nonneg _ _)
  rw [shellEnergy_norm_sq]
  nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg m]

private theorem shellBoost_apply (m φ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    shellBoost m φ p 0 = p 0 ∧ shellBoost m φ p 1 = p 1
      ∧ shellBoost m φ p 2 = cosh φ * p 2 + sinh φ * shellEnergy m ‖p‖ := by
  simp [shellBoost]
  ring

/-- The energy transforms as the fourth component: `E' = cosh φ E + sinh φ p₃`. -/
theorem shellEnergy_norm_shellBoost (m φ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    shellEnergy m ‖shellBoost m φ p‖ = cosh φ * shellEnergy m ‖p‖ + sinh φ * p 2 := by
  have h3 := abs_le.1 (abs_third_le_shellEnergy m p)
  have hE := shellEnergy_nonneg m ‖p‖
  have h0 : 0 ≤ cosh φ * shellEnergy m ‖p‖ + sinh φ * p 2 := by
    have h1 : |sinh φ| ≤ cosh φ := by
      have h := sinh_lt_cosh (-φ)
      rw [sinh_neg, cosh_neg] at h
      exact abs_le.2 ⟨by linarith, (sinh_lt_cosh _).le⟩
    have h2 : |sinh φ * p 2| ≤ cosh φ * shellEnergy m ‖p‖ := by
      rw [abs_mul]
      exact mul_le_mul h1 (abs_le.2 h3) (abs_nonneg _) (cosh_pos φ).le
    linarith [(abs_le.1 h2).1]
  refine (sq_eq_sq₀ (shellEnergy_nonneg _ _) h0).1 ?_
  obtain ⟨b0, b1, b2⟩ := shellBoost_apply m φ p
  have hE2 := shellEnergy_norm_sq m p
  rw [shellEnergy_norm_sq, b0, b1, b2]
  linear_combination (shellEnergy m ‖p‖ ^ 2 - p 2 ^ 2) * (-(cosh_sq_sub_sinh_sq φ)) - hE2

/-- The boost with `-φ` undoes the boost with `φ`. -/
theorem shellBoost_neg_shellBoost (m φ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    shellBoost m (-φ) (shellBoost m φ p) = p := by
  obtain ⟨b0, b1, b2⟩ := shellBoost_apply m φ p
  obtain ⟨c0, c1, c2⟩ := shellBoost_apply m (-φ) (shellBoost m φ p)
  rw [shellEnergy_norm_shellBoost, cosh_neg, sinh_neg, b2] at c2
  refine PiLp.ext fun i => ?_
  match i with
  | 0 => exact c0.trans b0
  | 1 => exact c1.trans b1
  | 2 =>
    refine c2.trans ?_
    linear_combination p 2 * cosh_sq_sub_sinh_sq φ

private theorem shellEnergy_norm_shellBoost_pos (m φ : ℝ) (p : EuclideanSpace ℝ (Fin 3))
    (hp : 0 < shellEnergy m ‖p‖) : 0 < shellEnergy m ‖shellBoost m φ p‖ := by
  refine (shellEnergy_nonneg _ _).lt_of_ne fun h => hp.ne' ?_
  have h1 := shellEnergy_norm_shellBoost m (-φ) (shellBoost m φ p)
  obtain ⟨-, -, b2⟩ := shellBoost_apply m φ p
  have h3 := abs_third_le_shellEnergy m (shellBoost m φ p)
  rw [shellBoost_neg_shellBoost, ← h] at h1
  rw [← h, abs_nonpos_iff] at h3
  rw [h1, h3, mul_zero, mul_zero, add_zero]

private theorem injective_shellBoost (m φ : ℝ) : Function.Injective (shellBoost m φ) :=
  Function.LeftInverse.injective (shellBoost_neg_shellBoost m φ)

private theorem surjective_shellBoost (m φ : ℝ) : Function.Surjective (shellBoost m φ) :=
  fun q => ⟨shellBoost m (-φ) q, by simpa using shellBoost_neg_shellBoost m (-φ) q⟩

/-- **The invariance of `d³p/E` under boosts**. -/
theorem lintegral_shellBoost (m φ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) :
    ∫⁻ p : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (shellEnergy m ‖p‖)⁻¹ * f (shellBoost m φ p)
      = ∫⁻ q : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (shellEnergy m ‖q‖)⁻¹ * f q := by
  set e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1 with he
  set s : Set (EuclideanSpace ℝ (Fin 3)) := {0}ᶜ with hs
  have hsm : MeasurableSet s := (measurableSet_singleton _).compl
  have hsae : s =ᵐ[volume] (univ : Set (EuclideanSpace ℝ (Fin 3))) :=
    ae_eq_univ.2 (by rw [hs, compl_compl, measure_singleton])
  have himage : shellBoost m φ '' s = {shellBoost m φ 0}ᶜ := by
    rw [hs, image_compl_eq ⟨injective_shellBoost m φ, surjective_shellBoost m φ⟩,
      image_singleton]
  have himae : shellBoost m φ '' s =ᵐ[volume] (univ : Set (EuclideanSpace ℝ (Fin 3))) :=
    ae_eq_univ.2 (by rw [himage, compl_compl, measure_singleton])
  have hE : ∀ p ∈ s, 0 < shellEnergy m ‖p‖ := fun p hp =>
    shellEnergy_pos m (norm_pos_iff.2 hp)
  set L : EuclideanSpace ℝ (Fin 3) → (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := fun p =>
    (cosh φ - 1) • EuclideanSpace.proj 2
      + (sinh φ / shellEnergy m ‖p‖) • innerSL ℝ p with hL
  set D : EuclideanSpace ℝ (Fin 3) → (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    fun p => ContinuousLinearMap.id ℝ _ + (L p).smulRight e with hD
  have hderiv : ∀ p ∈ s, HasFDerivWithinAt (shellBoost m φ) (D p) s p := by
    intro p hp
    have h0 : ‖p‖ ^ 2 + m ^ 2 ≠ 0 := by
      have : 0 < ‖p‖ := norm_pos_iff.2 hp
      positivity
    have hEd : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => shellEnergy m ‖q‖)
        ((shellEnergy m ‖p‖)⁻¹ • innerSL ℝ p) p := by
      have h1 := (((hasStrictFDerivAt_norm_sq p).hasFDerivAt).add_const (m ^ 2)).sqrt h0
      refine h1.congr_fderiv ?_
      ext v
      simp [shellEnergy]
      field_simp
    have h3 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q 2)
        (EuclideanSpace.proj (𝕜 := ℝ) 2) p := (EuclideanSpace.proj (𝕜 := ℝ) 2).hasFDerivAt
    have h4 := (hasFDerivAt_id p).add
      (((h3.const_mul (cosh φ - 1)).add (hEd.const_mul (sinh φ))).smul_const e)
    refine (h4.congr_fderiv ?_).hasFDerivWithinAt
    simp only [hD, hL, smul_smul, div_eq_mul_inv]
  have hdet : ∀ p ∈ s, (D p).det = shellEnergy m ‖shellBoost m φ p‖ / shellEnergy m ‖p‖ := by
    intro p hp
    have h0 := (hE p hp).ne'
    set b := EuclideanSpace.basisFun (Fin 3) ℝ with hb
    have hM : LinearMap.toMatrix b.toBasis b.toBasis (D p : _ →ₗ[ℝ] _)
        = !![1, 0, 0; 0, 1, 0;
          sinh φ / shellEnergy m ‖p‖ * p 0, sinh φ / shellEnergy m ‖p‖ * p 1,
          cosh φ + sinh φ / shellEnergy m ‖p‖ * p 2] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [LinearMap.toMatrix_apply, hb, hD, hL, he, EuclideanSpace.inner_single_right]
      ring
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b.toBasis, hM, Matrix.det_fin_three,
      shellEnergy_norm_shellBoost]
    simp
    field_simp
  have hcv := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hsm hderiv
    ((injective_shellBoost m φ).injOn)
    (fun q => ENNReal.ofReal (shellEnergy m ‖q‖)⁻¹ * f q)
  rw [setLIntegral_congr himae, setLIntegral_univ] at hcv
  rw [hcv, ← setLIntegral_univ, ← setLIntegral_congr hsae]
  refine setLIntegral_congr_fun hsm fun p hp => ?_
  have h1 := hE p hp
  have h2 := shellEnergy_norm_shellBoost_pos m φ p h1
  rw [hdet p hp, abs_of_pos (div_pos h2 h1), ← mul_assoc,
    ← ENNReal.ofReal_mul (div_pos h2 h1).le]
  congr 2
  field_simp

/-- **The invariance of `d³p/E` under rotations** (and reflections). -/
theorem lintegral_shellRotation (m : ℝ)
    (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) :
    ∫⁻ p : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (shellEnergy m ‖p‖)⁻¹ * f (R p)
      = ∫⁻ q : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (shellEnergy m ‖q‖)⁻¹ * f q := by
  have h := R.measurePreserving.lintegral_comp_emb R.toHomeomorph.measurableEmbedding
    (fun q => ENNReal.ofReal (shellEnergy m ‖q‖)⁻¹ * f q)
  simpa only [R.norm_map] using h

end PhysicsMath.Mathematics
