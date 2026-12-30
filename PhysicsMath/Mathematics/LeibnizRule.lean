module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Leibniz's rule with a variable end point

`d/dx ∫_a^x K(x, u) du = K(x, x) + ∫_a^x ∂_x K(x, u) du`. Pure analysis; no physical assumption is
used.

## Main results
- `hasDerivAt_integral_self`
-/

@[expose] public section

open MeasureTheory Set Function
open scoped Topology

namespace PhysicsMath.Mathematics

/-- **Leibniz's rule** for an integral whose end point is the parameter, for `K` and `∂_x K`
continuous in both variables. -/
theorem hasDerivAt_integral_self {K K' : ℝ → ℝ → ℝ} (hK : Continuous ↿K) (hK' : Continuous ↿K')
    (hd : ∀ x u, HasDerivAt (fun x => K x u) (K' x u) x) (a x : ℝ) :
    HasDerivAt (fun x => ∫ u in a..x, K x u) (K x x + ∫ u in a..x, K' x u) x := by
  have hKx : ∀ x, Continuous (K x) := fun x => hK.comp (continuous_const.prodMk continuous_id)
  have hK'x : ∀ x, Continuous (K' x) := fun x => hK'.comp (continuous_const.prodMk continuous_id)
  have hfix : ∀ x y : ℝ,
      HasDerivAt (fun x => ∫ u in a..y, K x u) (∫ u in a..y, K' x u) x := by
    intro x y
    obtain ⟨M, hM⟩ := ((isCompact_closedBall x 1).prod (isCompact_uIcc (a := a) (b := y))
      ).exists_bound_of_continuousOn (f := ↿K') hK'.continuousOn
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := K) (F' := K') (bound := fun _ => M) (Metric.closedBall_mem_nhds x one_pos)
      (Filter.Eventually.of_forall fun x => (hKx x).aestronglyMeasurable)
      ((hKx x).intervalIntegrable _ _) (hK'x x).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u hu z hz => hM (z, u) ⟨hz, uIoc_subset_uIcc hu⟩)
      intervalIntegrable_const (Filter.Eventually.of_forall fun u _ z _ => hd z u)).2
  have hCLM : Continuous fun c : ℝ => ContinuousLinearMap.toSpanSingleton ℝ c := by
    have e : (fun c : ℝ => ContinuousLinearMap.toSpanSingleton ℝ c)
        = fun c => c • ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ) := by
      funext c
      ext
      simp
    rw [e]
    exact continuous_id.smul continuous_const
  have h := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := (x, x))
    (f := fun x y => ∫ u in a..y, K x u)
    (f₁ := fun x y => ContinuousLinearMap.toSpanSingleton ℝ (∫ u in a..y, K' x u))
    (f₂ := fun x y => ContinuousLinearMap.toSpanSingleton ℝ (K x y))
    (Filter.Eventually.of_forall fun v => (hfix v.1 v.2).hasFDerivAt)
    (Filter.Eventually.of_forall fun v =>
      (((hKx v.1).integral_hasStrictDerivAt a v.2).hasDerivAt).hasFDerivAt)
    ?_ ?_
  · have hdiag : HasDerivAt (fun y : ℝ => (y, y)) (1, 1) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_id x)
    have h' := h.hasFDerivAt.comp_hasDerivAt (f := fun y : ℝ => (y, y)) x hdiag
    refine h'.congr_deriv ?_
    simp [ContinuousLinearMap.coprod_apply, Function.HasUncurry.uncurry, add_comm]
  · have hc : Continuous fun v : ℝ × ℝ => ∫ u in a..v.2, K' v.1 u :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (f := fun (v : ℝ × ℝ) u => K' v.1 u) (s := Prod.snd)
        (hK'.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)) continuous_snd
    exact (hCLM.comp hc).continuousAt
  · exact (hCLM.comp hK).continuousAt

end PhysicsMath.Mathematics
