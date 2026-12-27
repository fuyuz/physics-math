module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Functions with vanishing weak gradient

A locally integrable function on a finite-dimensional real vector space whose derivatives vanish in
the sense of distributions is constant almost everywhere. Pure mathematics; no physical assumption
is used.

## Main results
- `ae_eq_const_of_forall_integral_fderiv_smul_eq_zero`

## References
- L. C. Evans, *Partial Differential Equations*, Ch. 5
-/

@[expose] public section

open MeasureTheory Filter ContinuousLinearMap
open scoped Topology ContDiff Convolution

namespace PhysicsMath.Mathematics

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **A function with vanishing weak gradient is constant**: if `∫ (∂ᵥ φ) w = 0` for all test
functions `φ` and all directions `v`, then `w` is almost everywhere equal to a constant. -/
theorem ae_eq_const_of_forall_integral_fderiv_smul_eq_zero {w : E → F}
    (hw : LocallyIntegrable w μ)
    (h : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ v : E, ∫ x, fderiv ℝ φ x v • w x ∂μ = 0) :
    ∃ c : F, ∀ᵐ x ∂μ, w x = c := by
  set φ : ℕ → ContDiffBump (0 : E) := fun n =>
    ⟨1 / ((n : ℝ) + 2), 2 / ((n : ℝ) + 2), by positivity,
      div_lt_div_of_pos_right one_lt_two (by positivity)⟩ with hφ
  set u : ℕ → E → F := fun n => (φ n).normed μ ⋆[lsmul ℝ ℝ, μ] w with hu
  have hder : ∀ n x, HasFDerivAt (u n) (0 : E →L[ℝ] F) x := by
    intro n x
    have hcs : HasCompactSupport ((φ n).normed μ) := (φ n).hasCompactSupport_normed
    have hcd : ContDiff ℝ 1 ((φ n).normed μ) := (φ n).contDiff_normed
    have hd := hcs.hasFDerivAt_convolution_left (lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) hcd hw x
    have h0 : (fderiv ℝ ((φ n).normed μ)
        ⋆[(lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).precompL E, μ] w) x = 0 := by
      refine ContinuousLinearMap.ext fun v => ?_
      have hex : ConvolutionExistsAt (fderiv ℝ ((φ n).normed μ)) w x
          ((lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).precompL E) μ :=
        (hcs.fderiv ℝ).convolutionExists_left _ (hcd.continuous_fderiv one_ne_zero) hw x
      rw [convolution_def, ContinuousLinearMap.integral_apply hex, zero_apply]
      simp only [precompL_apply, lsmul_apply]
      have hg : ContDiff ℝ ∞ fun y => (φ n).normed μ (x - y) :=
        (φ n).contDiff_normed.comp (contDiff_const.sub contDiff_id)
      have hgs : HasCompactSupport fun y => (φ n).normed μ (x - y) :=
        hcs.comp_homeomorph (Homeomorph.subLeft x)
      have hgd : ∀ y, fderiv ℝ (fun y => (φ n).normed μ (x - y)) y v
          = -(fderiv ℝ ((φ n).normed μ) (x - y) v) := by
        intro y
        have hsub : HasFDerivAt (fun y : E => x - y) (-ContinuousLinearMap.id ℝ E) y :=
          (hasFDerivAt_id y).const_sub x
        have hf := (hcd.differentiable one_ne_zero (x - y)).hasFDerivAt.comp y hsub
        have e : ((φ n).normed μ ∘ fun y => x - y) = fun y => (φ n).normed μ (x - y) := rfl
        rw [e] at hf
        rw [hf.fderiv, comp_apply, neg_apply, id_apply, map_neg]
      have h1 := h _ hg hgs v
      simp_rw [hgd, neg_smul] at h1
      rw [integral_neg, neg_eq_zero] at h1
      rw [← integral_sub_left_eq_self _ μ x]
      simpa only [sub_sub_cancel] using h1
    rwa [h0] at hd
  have hconst : ∀ n x, u n x = u n 0 := fun n x =>
    is_const_of_fderiv_eq_zero (fun y => (hder n y).differentiableAt)
      (fun y => (hder n y).fderiv) x 0
  have hr : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := by
    have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    rw [mul_zero] at h0
    refine squeeze_zero (fun n => (φ n).rOut_pos.le) (fun n => ?_) h0
    change 2 / ((n : ℝ) + 2) ≤ 2 * (1 / ((n : ℝ) + 1))
    rw [mul_one_div]
    gcongr
    norm_num
  have hlim := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := μ) (K := 2) hr
    (Eventually.of_forall fun n => by
      change 2 / ((n : ℝ) + 2) ≤ 2 * (1 / ((n : ℝ) + 2))
      rw [mul_one_div]) hw
  obtain ⟨x₀, hx₀⟩ := hlim.exists
  refine ⟨w x₀, ?_⟩
  filter_upwards [hlim] with x hx
  refine tendsto_nhds_unique hx (hx₀.congr fun n => ?_)
  change u n x₀ = u n x
  rw [hconst n x₀, hconst n x]

end PhysicsMath.Mathematics
