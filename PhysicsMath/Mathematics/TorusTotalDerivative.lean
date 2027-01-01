module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The integral of a partial derivative over a period square

The partial derivative of a `C¹` function on the plane that has the period `L` in that direction
integrates to zero over the square `[0, L]²`. No physical assumption is used.

## Main results
- `integral_integral_fderiv_fst`, `integral_integral_fderiv_snd`
-/

@[expose] public section

open MeasureTheory intervalIntegral

namespace PhysicsMath.Mathematics

variable {F : ℝ × ℝ → ℝ} {L : ℝ}

private theorem continuous_fderiv_apply_of_contDiff (hF : ContDiff ℝ 1 F) (v : ℝ × ℝ) :
    Continuous fun k => fderiv ℝ F k v :=
  (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- `∫∫ ∂₂F = 0` for a function of period `L` in the second variable. -/
theorem integral_integral_fderiv_snd (hF : ContDiff ℝ 1 F) (h : ∀ k, F (k + (0, L)) = F k) :
    ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, fderiv ℝ F (x, y) (0, 1) = 0 := by
  have inner : ∀ x, ∫ y in (0 : ℝ)..L, fderiv ℝ F (x, y) (0, 1) = 0 := by
    intro x
    have hd : ∀ y, HasDerivAt (fun y => F (x, y)) (fderiv ℝ F (x, y) (0, 1)) y := fun y =>
      ((hF.differentiable one_ne_zero) (x, y)).hasFDerivAt.comp_hasDerivAt y
        ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
    have hc : Continuous fun y => fderiv ℝ F (x, y) (0, 1) :=
      (continuous_fderiv_apply_of_contDiff hF _).comp (continuous_const.prodMk continuous_id)
    rw [integral_eq_sub_of_hasDerivAt (fun y _ => hd y) (hc.intervalIntegrable _ _), sub_eq_zero]
    simpa using h (x, 0)
  simp only [inner, intervalIntegral.integral_zero]

/-- `∫∫ ∂₁F = 0` for a function of period `L` in the first variable. -/
theorem integral_integral_fderiv_fst (hF : ContDiff ℝ 1 F) (h : ∀ k, F (k + (L, 0)) = F k) :
    ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, fderiv ℝ F (x, y) (1, 0) = 0 := by
  have hc := continuous_fderiv_apply_of_contDiff hF (1, 0)
  rw [intervalIntegral_intervalIntegral_swap
    (F := fun x y => fderiv ℝ F (x, y) (1, 0))]
  swap
  · refine (ContinuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
      hc.continuousOn).mono_set (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  have inner : ∀ y, ∫ x in (0 : ℝ)..L, fderiv ℝ F (x, y) (1, 0) = 0 := by
    intro y
    have hd : ∀ x, HasDerivAt (fun x => F (x, y)) (fderiv ℝ F (x, y) (1, 0)) x := fun x =>
      ((hF.differentiable one_ne_zero) (x, y)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
    have hc' : Continuous fun x => fderiv ℝ F (x, y) (1, 0) :=
      hc.comp (continuous_id.prodMk continuous_const)
    rw [integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc'.intervalIntegrable _ _), sub_eq_zero]
    simpa using h (0, y)
  simp only [inner, intervalIntegral.integral_zero]

end PhysicsMath.Mathematics
