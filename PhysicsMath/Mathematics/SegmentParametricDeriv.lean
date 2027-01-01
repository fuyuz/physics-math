module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Differentiating an integral over a segment of a function on an open set

For a function `H (u, t)` that is `C¹` on an open set containing the segment `{u₀} × [a, b]`, the
integral over `t` may be differentiated in `u` at `u₀` under the integral sign.
-/

@[expose] public section

open MeasureTheory Set Metric Filter
open scoped Topology

namespace PhysicsMath.Mathematics

/-- `d/du ∫ₐᵇ H (u, t) dt = ∫ₐᵇ ∂H/∂u (u, t) dt` for `H` that is `C¹` on an open set containing
the segment of integration. -/
theorem hasDerivAt_intervalIntegral_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : ℝ × ℝ → E} {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hH : ContDiffOn ℝ 1 H V) {a b u₀ : ℝ} (hK : ∀ t ∈ uIcc a b, (u₀, t) ∈ V) :
    HasDerivAt (fun u => ∫ t in a..b, H (u, t))
      (∫ t in a..b, fderiv ℝ H (u₀, t) (1, 0)) u₀ := by
  obtain ⟨δ, hδ, hsub⟩ :=
    (isCompact_singleton.prod isCompact_uIcc).exists_cthickening_subset_open hV
      (show ({u₀} : Set ℝ) ×ˢ uIcc a b ⊆ V by
        rintro ⟨u, t⟩ ⟨rfl, ht⟩
        exact hK t ht)
  have htube : closedBall u₀ δ ×ˢ uIcc a b ⊆ V := by
    rintro ⟨u, t⟩ ⟨hu, ht⟩
    refine hsub (mem_cthickening_of_dist_le (u, t) (u₀, t) δ _ ⟨rfl, ht⟩ ?_)
    rw [Prod.dist_eq, dist_self, max_le_iff]
    exact ⟨mem_closedBall.1 hu, hδ.le⟩
  have hH' : ContinuousOn (fderiv ℝ H) V := hH.continuousOn_fderiv_of_isOpen hV le_rfl
  obtain ⟨M, hM⟩ := ((isCompact_closedBall u₀ δ).prod
    isCompact_uIcc).exists_bound_of_continuousOn (hH'.mono htube)
  have hline : ∀ u ∈ closedBall u₀ δ, ContinuousOn (fun t => H (u, t)) (uIcc a b) :=
    fun u hu => hH.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      fun t ht => htube ⟨hu, ht⟩
  have hline' : ContinuousOn (fun t => fderiv ℝ H (u₀, t) (1, 0)) (uIcc a b) :=
    (hH'.comp (continuousOn_const.prodMk continuousOn_id)
      fun t ht => htube ⟨mem_closedBall_self hδ.le, ht⟩).clm_apply continuousOn_const
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u t => H (u, t)) (F' := fun u t => fderiv ℝ H (u, t) (1, 0)) (x₀ := u₀)
    (bound := fun _ => M) (a := a) (b := b) (μ := volume) (s := ball u₀ δ)
    (ball_mem_nhds _ hδ) ?_
    (hline u₀ (mem_closedBall_self hδ.le)).intervalIntegrable
    ((hline'.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc) ?_
    intervalIntegrable_const ?_).2
  · filter_upwards [ball_mem_nhds u₀ hδ] with u hu
    exact ((hline u (ball_subset_closedBall hu)).mono uIoc_subset_uIcc).aestronglyMeasurable
      measurableSet_uIoc
  · refine Eventually.of_forall fun t ht u hu => ?_
    have h := hM (u, t) ⟨ball_subset_closedBall hu, uIoc_subset_uIcc ht⟩
    refine ((fderiv ℝ H (u, t)).le_opNorm (1, 0)).trans ?_
    have h1 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    rwa [h1, mul_one]
  · refine Eventually.of_forall fun t ht u hu => ?_
    have hp : (u, t) ∈ V := htube ⟨ball_subset_closedBall hu, uIoc_subset_uIcc ht⟩
    exact (((hH.contDiffAt (hV.mem_nhds hp)).differentiableAt
      one_ne_zero).hasFDerivAt).comp_hasDerivAt (f := fun u => (u, t)) u
      ((hasDerivAt_id u).prodMk (hasDerivAt_const u t))

end PhysicsMath.Mathematics
