module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Integrals over discs: polar coordinates and the inverse distance

Pure analysis in the plane; no physical assumption is used.

## Main results
- `integral_ball_eq_integral_circleMap`: an integral over a disc as an integral over circles
- `integrableOn_ball_inv_norm_sub`: `1/‖z - w‖` is integrable on every disc
-/

@[expose] public section

open Complex MeasureTheory Set Metric
open Real hiding log

namespace PhysicsMath.Mathematics

/-- The inverse distance to a point is integrable on every disc of the plane. -/
theorem integrableOn_ball_inv_norm_sub (w : ℂ) (R : ℝ) :
    IntegrableOn (fun z => ‖z - w‖⁻¹) (ball 0 R) := by
  have h : LocallyIntegrable (fun z : ℂ => ‖z‖⁻¹) :=
    locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1)
      (by rw [Complex.finrank_real_complex]; norm_num)
      (by rw [Complex.finrank_real_complex]; norm_num)
      (Filter.Eventually.of_forall fun z => by
        rw [norm_inv, norm_norm, one_mul, Real.rpow_neg_one])
      (by fun_prop : Measurable fun z : ℂ => ‖z‖⁻¹).aestronglyMeasurable
  have h1 := (measurePreserving_sub_right volume w).integrableOn_comp_preimage
    (Homeomorph.subRight w).measurableEmbedding (f := fun z : ℂ => ‖z‖⁻¹)
    (s := closedBall 0 (R + ‖w‖))
  refine (h1.2 (h.integrableOn_isCompact (isCompact_closedBall _ _))).mono_set fun z hz => ?_
  rw [mem_ball_zero_iff] at hz
  rw [mem_preimage, mem_closedBall_zero_iff]
  exact (norm_sub_le z w).trans (by linarith)

private theorem polarCoord_symm_eq_circleMap (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
  rw [Complex.polarCoord_symm_apply, circleMap_zero, exp_mul_I]
  push_cast
  ring

/-- **Polar coordinates on a disc**: the integral is that of `r` times the integral over the circle
of radius `r`. -/
theorem integral_ball_eq_integral_circleMap {f : ℂ → ℝ} {R : ℝ} (hm : Measurable f)
    (hf : IntegrableOn f (ball 0 R)) :
    ∫ z in ball 0 R, f z = ∫ r in Ioo 0 R, r * ∫ θ in -π..π, f (circleMap 0 r θ) := by
  set g := (ball (0 : ℂ) R).indicator f with hg
  have hgi : Integrable g := hf.integrable_indicator measurableSet_ball
  have hgm : Measurable g := hm.indicator measurableSet_ball
  have hc : Measurable fun p : ℝ × ℝ => circleMap 0 p.1 p.2 := by
    unfold circleMap
    fun_prop
  have hint : IntegrableOn (fun p : ℝ × ℝ => p.1 • g (circleMap 0 p.1 p.2))
      (Ioi 0 ×ˢ Ioo (-π) π) := by
    refine ⟨(measurable_fst.smul (hgm.comp hc)).aestronglyMeasurable, ?_⟩
    have h := Complex.lintegral_comp_polarCoord_symm fun z => ‖g z‖ₑ
    simp only [polarCoord_symm_eq_circleMap, polarCoord_target] at h
    refine lt_of_eq_of_lt ?_ hgi.2
    rw [← h]
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
    have hp1 : 0 < p.1 := hp.1
    simp only [eNorm_smul, Real.eNorm_of_nonneg hp1.le]
    rfl
  have h1 : ∫ z, g z = ∫ p in Ioi 0 ×ˢ Ioo (-π) π, p.1 • g (circleMap 0 p.1 p.2) := by
    rw [← Complex.integral_comp_polarCoord_symm g, polarCoord_target]
    simp only [polarCoord_symm_eq_circleMap]
  rw [← integral_indicator measurableSet_ball, ← hg, h1, Measure.volume_eq_prod,
    setIntegral_prod _ hint, ← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  by_cases hr : 0 < r
  swap
  · rw [indicator_of_notMem (show r ∉ Ioi 0 from hr),
      indicator_of_notMem (show r ∉ Ioo 0 R from fun h => hr h.1)]
  rw [indicator_of_mem (show r ∈ Ioi 0 from hr)]
  have hmem : ∀ θ, circleMap 0 r θ ∈ ball (0 : ℂ) R ↔ r < R := fun θ => by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr]
  have hθ : ∫ θ in -π..π, f (circleMap 0 r θ) = ∫ θ in Ioo (-π) π, f (circleMap 0 r θ) := by
    rw [intervalIntegral.integral_of_le (by linarith [pi_pos]), integral_Ioc_eq_integral_Ioo]
  by_cases hrR : r < R
  · rw [indicator_of_mem (show r ∈ Ioo 0 R from ⟨hr, hrR⟩), hθ]
    simp only [hg, indicator_of_mem ((hmem _).2 hrR), smul_eq_mul]
    exact integral_const_mul _ _
  · rw [indicator_of_notMem (show r ∉ Ioo 0 R from fun h => hrR h.2)]
    simp only [hg, indicator_of_notMem (mt (hmem _).1 hrR), smul_zero, integral_zero]

end PhysicsMath.Mathematics
