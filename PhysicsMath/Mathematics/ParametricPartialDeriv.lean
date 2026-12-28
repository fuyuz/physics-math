module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import PhysicsMath.Mathematics.PartialDeriv

/-!
# Partial derivatives of integrals with parameters

Differentiation under the integral sign for the partial derivatives on `Fin d → ℝ`: for an average
over `s ∈ [0, 1]` and for a convolution with a compactly supported weight. Pure analysis; no
physical assumption is used.

## Main results
- `partialDeriv_intervalIntegral`: `∂_i ∫₀¹ f (p, s) ds = ∫₀¹ ∂_i f (p, s) ds`
- `partialDeriv_integral_weight_smul`: `∂_i ∫ w(y) F(p - L y) dy = ∫ w(y) ∂_i F(p - L y) dy`
-/

@[expose] public section

open MeasureTheory Set Metric
open scoped ContDiff Topology

namespace PhysicsMath.Mathematics

variable {d : ℕ}

/-- **Differentiation under the integral sign** for an average over `[0, 1]`. -/
theorem hasFDerivAt_intervalIntegral {f : (Fin d → ℝ) × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (p : Fin d → ℝ) :
    HasFDerivAt (fun q => ∫ s in (0 : ℝ)..1, f (q, s))
      (∫ s in (0 : ℝ)..1, (fderiv ℝ f (p, s)).comp
        (ContinuousLinearMap.inl ℝ (Fin d → ℝ) ℝ)) p := by
  set F' : (Fin d → ℝ) → ℝ → (Fin d → ℝ) →L[ℝ] ℝ := fun q s =>
    (fderiv ℝ f (q, s)).comp (ContinuousLinearMap.inl ℝ (Fin d → ℝ) ℝ) with hF'
  have hF'c : Continuous fun z : (Fin d → ℝ) × ℝ => F' z.1 z.2 :=
    (hf.continuous_fderiv one_ne_zero).clm_comp continuous_const
  have hfc : ∀ q : Fin d → ℝ, Continuous fun s => f (q, s) := fun q =>
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall p 1).prod
    (isCompact_uIcc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn hF'c.continuousOn
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (F := fun q s => f (q, s)) (F' := F') (bound := fun _ => C)
    (s := closedBall p 1) (closedBall_mem_nhds p one_pos)
    (Filter.Eventually.of_forall fun q => (hfc q).aestronglyMeasurable)
    ((hfc p).intervalIntegrable _ _)
    (hF'c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun s hs q hq => hC (q, s) ⟨hq, uIoc_subset_uIcc hs⟩)
    intervalIntegrable_const (ae_of_all _ fun s _ q _ => ?_)
  exact ((hf.differentiable one_ne_zero (q, s)).hasFDerivAt).comp q
    (hasFDerivAt_prodMk_left q s)

theorem differentiable_intervalIntegral {f : (Fin d → ℝ) × ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Differentiable ℝ fun q => ∫ s in (0 : ℝ)..1, f (q, s) := fun p =>
  (hasFDerivAt_intervalIntegral hf p).differentiableAt

/-- `∂_i ∫₀¹ f (p, s) ds = ∫₀¹ ∂_i f (p, s) ds` for a `C¹` function `f`. -/
theorem partialDeriv_intervalIntegral {f : (Fin d → ℝ) × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (i : Fin d) (p : Fin d → ℝ) :
    partialDeriv i (fun q => ∫ s in (0 : ℝ)..1, f (q, s)) p
      = ∫ s in (0 : ℝ)..1, partialDeriv i (fun q => f (q, s)) p := by
  have hc : Continuous fun s => (fderiv ℝ f (p, s)).comp
      (ContinuousLinearMap.inl ℝ (Fin d → ℝ) ℝ) :=
    ((hf.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id)).clm_comp
      continuous_const
  rw [partialDeriv, (hasFDerivAt_intervalIntegral hf p).fderiv,
    ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have h : HasFDerivAt (fun q => f (q, s)) ((fderiv ℝ f (p, s)).comp
      (ContinuousLinearMap.inl ℝ (Fin d → ℝ) ℝ)) p :=
    ((hf.differentiable one_ne_zero (p, s)).hasFDerivAt).comp p (hasFDerivAt_prodMk_left p s)
  simp only [partialDeriv, h.fderiv]

/-- **Differentiation under the integral sign** for a convolution: the weight `w` is continuous with
compact support, the function `F` is `C¹`. -/
theorem hasFDerivAt_integral_weight {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] {μ : Measure Y}
    [IsFiniteMeasureOnCompacts μ] {w : Y → ℝ} (hw : Continuous w) (hws : HasCompactSupport w)
    {F : (Fin d → ℝ) → ℝ} (hF : ContDiff ℝ 1 F) (L : Y →L[ℝ] (Fin d → ℝ)) (p : Fin d → ℝ) :
    HasFDerivAt (fun q => ∫ y, w y * F (q - L y) ∂μ)
      (∫ y, w y • fderiv ℝ F (p - L y) ∂μ) p := by
  have hF'c : Continuous fun z : (Fin d → ℝ) × Y => fderiv ℝ F (z.1 - L z.2) :=
    (hF.continuous_fderiv one_ne_zero).comp (continuous_fst.sub (L.continuous.comp continuous_snd))
  have hFc : ∀ q : Fin d → ℝ, Continuous fun y => w y * F (q - L y) := fun q =>
    hw.mul (hF.continuous.comp (continuous_const.sub L.continuous))
  obtain ⟨C, hC⟩ := ((isCompact_closedBall p 1).prod hws).exists_bound_of_continuousOn
    hF'c.continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (F := fun q y => w y * F (q - L y)) (F' := fun q y => w y • fderiv ℝ F (q - L y))
    (bound := fun y => |w y| * C) (s := closedBall p 1) (closedBall_mem_nhds p one_pos)
    (Filter.Eventually.of_forall fun q => (hFc q).aestronglyMeasurable)
    ((hFc p).integrable_of_hasCompactSupport hws.mul_right)
    (hw.smul (hF'c.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    (ae_of_all _ fun y q hq => ?_)
    ((hw.abs.mul continuous_const).integrable_of_hasCompactSupport
      ((hws.comp_left (g := fun a : ℝ => |a|) abs_zero).mul_right))
    (ae_of_all _ fun y q _ => ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    by_cases hy : y ∈ tsupport w
    · exact mul_le_mul_of_nonneg_left (hC (q, y) ⟨hq, hy⟩) (abs_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hy]
  · have h := ((hF.differentiable one_ne_zero (q - L y)).hasFDerivAt).comp q
      ((hasFDerivAt_id q).sub_const (L y))
    exact h.const_mul (w y)

theorem partialDeriv_integral_weight {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] {μ : Measure Y}
    [IsFiniteMeasureOnCompacts μ] {w : Y → ℝ} (hw : Continuous w) (hws : HasCompactSupport w)
    {F : (Fin d → ℝ) → ℝ} (hF : ContDiff ℝ 1 F) (L : Y →L[ℝ] (Fin d → ℝ)) (i : Fin d)
    (p : Fin d → ℝ) :
    partialDeriv i (fun q => ∫ y, w y * F (q - L y) ∂μ) p
      = ∫ y, w y * partialDeriv i F (p - L y) ∂μ := by
  have hint : Integrable (fun y => w y • fderiv ℝ F (p - L y)) μ :=
    (hw.smul ((hF.continuous_fderiv one_ne_zero).comp
      (continuous_const.sub L.continuous))).integrable_of_hasCompactSupport hws.smul_right
  rw [partialDeriv, (hasFDerivAt_integral_weight hw hws hF L p).fderiv,
    ContinuousLinearMap.integral_apply hint]
  rfl

end PhysicsMath.Mathematics
