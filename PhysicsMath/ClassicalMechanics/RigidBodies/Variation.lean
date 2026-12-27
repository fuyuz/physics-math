module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import PhysicsMath.ClassicalMechanics.Lagrangian.FirstVariation

/-!
# The first variation of the action along a family of paths

`Lagrangian/FirstVariation.lean` differentiates the action along the variations `x + ε η`. Variations
by rigid motions are not of this form, so here the action is differentiated along an arbitrary family
`ε ↦ y ε` of paths that is `C²` jointly in `ε` and the time. The result is the same integral with the
variation `δ t = ∂y/∂ε` at `ε = 0` in place of `η`. No physics is used in this file.

## Main results
- `hasDerivAt_action_family`: the first variation along a family of paths

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §2
-/

@[expose] public section

open MeasureTheory Set Metric
open scoped Topology

namespace PhysicsMath.ClassicalMechanics.RigidBodies

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The first variation of the action** along a family of paths `y ε` that is `C²` on an open set
`W` of pairs `(ε, t)` containing `{0} × [a, b]`. -/
theorem hasDerivAt_action_family (L : Lagrangian F) (y : ℝ → ℝ → F) {W : Set (ℝ × ℝ)}
    (hW : IsOpen W) (hy : ContDiffOn ℝ 2 (Function.uncurry y) W) {a b : ℝ}
    (hab : ∀ t ∈ uIcc a b, ((0 : ℝ), t) ∈ W)
    (hmem : ∀ t ∈ uIcc a b, (t, y 0 t, deriv (y 0) t) ∈ L.domain) :
    HasDerivAt (fun ε : ℝ => L.action a b (y ε))
      (∫ t in a..b, (L.force t (y 0 t) (deriv (y 0) t) (deriv (fun ε => y ε t) 0)
        + L.momentum t (y 0 t) (deriv (y 0) t)
          (deriv (fun r => deriv (fun ε => y ε r) 0) t))) 0 := by
  set Y : ℝ × ℝ → F := Function.uncurry y with hYdef
  set Lf : ℝ × F × F → ℝ := fun p => L.toFun p.1 p.2.1 p.2.2 with hLf
  set D : ℝ × ℝ → F := fun p => fderiv ℝ Y p (0, 1) with hDdef
  set G : ℝ × ℝ → ℝ × F × F := fun p => (p.2, Y p, D p) with hGdef
  have hYat : ∀ p ∈ W, ContDiffAt ℝ 2 Y p := fun p hp => hy.contDiffAt (hW.mem_nhds hp)
  have hYd : ∀ p ∈ W, HasFDerivAt Y (fderiv ℝ Y p) p := fun p hp =>
    ((hYat p hp).differentiableAt two_ne_zero).hasFDerivAt
  have hD1 : ContDiffOn ℝ 1 D W :=
    (hy.fderiv_of_isOpen hW (by norm_num)).clm_apply contDiffOn_const
  have hG1 : ContDiffOn ℝ 1 G W :=
    contDiffOn_snd.prodMk ((hy.of_le (by norm_num)).prodMk hD1)
  -- the partial derivatives of `y`
  have htime : ∀ p ∈ W, HasDerivAt (y p.1) (D p) p.2 := fun p hp =>
    (hYd p hp).comp_hasDerivAt (f := fun r => (p.1, r)) p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  have heps : ∀ p ∈ W, HasDerivAt (fun ε => y ε p.2) (fderiv ℝ Y p (1, 0)) p.1 := fun p hp =>
    (hYd p hp).comp_hasDerivAt (f := fun ε => (ε, p.2)) p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  -- the states that `L` describes
  set V : Set (ℝ × ℝ) := W ∩ G ⁻¹' L.domain with hVdef
  have hV : IsOpen V := hG1.continuousOn.isOpen_inter_preimage hW L.isOpen_domain
  have hKV : ({0} : Set ℝ) ×ˢ uIcc a b ⊆ V := by
    rintro ⟨ε, t⟩ ⟨rfl, ht⟩
    refine ⟨hab t ht, ?_⟩
    change (t, y 0 t, D (0, t)) ∈ L.domain
    rw [← (htime (0, t) (hab t ht)).deriv]
    exact hmem t ht
  obtain ⟨δ, hδ, hsub⟩ :=
    (isCompact_singleton.prod isCompact_uIcc).exists_cthickening_subset_open hV hKV
  have htube : closedBall (0 : ℝ) δ ×ˢ uIcc a b ⊆ V := by
    rintro ⟨ε, t⟩ ⟨hε, ht⟩
    refine hsub (mem_cthickening_of_dist_le (ε, t) (0, t) δ _ ⟨rfl, ht⟩ ?_)
    rw [Prod.dist_eq, dist_self, max_le_iff]
    exact ⟨mem_closedBall.1 hε, hδ.le⟩
  set H : ℝ × ℝ → ℝ := fun p => Lf (G p) with hHdef
  have hH1 : ContDiffOn ℝ 1 H V :=
    (L.contDiffOn.of_le (by norm_num)).comp (hG1.mono inter_subset_left) fun p hp => hp.2
  have hHd : ∀ p ∈ V, HasFDerivAt H (fderiv ℝ H p) p := fun p hp =>
    ((hH1.contDiffAt (hV.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
  have hH' : ContinuousOn (fderiv ℝ H) V := hH1.continuousOn_fderiv_of_isOpen hV le_rfl
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℝ) δ).prod isCompact_uIcc).exists_bound_of_continuousOn
    (hH'.mono htube)
  have hline : ∀ ε ∈ closedBall (0 : ℝ) δ, ContinuousOn (fun t => H (ε, t)) (uIcc a b) :=
    fun ε hε => hH1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      fun t ht => htube ⟨hε, ht⟩
  have hline' : ContinuousOn (fun t => fderiv ℝ H (0, t) (1, 0)) (uIcc a b) :=
    (hH'.comp (continuousOn_const.prodMk continuousOn_id)
      fun t ht => htube ⟨mem_closedBall_self hδ.le, ht⟩).clm_apply continuousOn_const
  have hder := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun ε t => H (ε, t)) (F' := fun ε t => fderiv ℝ H (ε, t) (1, 0)) (x₀ := (0 : ℝ))
    (bound := fun _ => M) (a := a) (b := b) (μ := volume) (s := ball 0 δ)
    (ball_mem_nhds _ hδ)
    (by
      filter_upwards [ball_mem_nhds (0 : ℝ) hδ] with ε hε
      exact ((hline ε (ball_subset_closedBall hε)).mono uIoc_subset_uIcc).aestronglyMeasurable
        measurableSet_uIoc)
    (hline 0 (mem_closedBall_self hδ.le)).intervalIntegrable
    ((hline'.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (Filter.Eventually.of_forall fun t ht ε hε => by
      have h := hM (ε, t) ⟨ball_subset_closedBall hε, uIoc_subset_uIcc ht⟩
      refine ((fderiv ℝ H (ε, t)).le_opNorm (1, 0)).trans ?_
      have h1 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      rwa [h1, mul_one])
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t ht ε hε => by
      have hp : (ε, t) ∈ V := htube ⟨ball_subset_closedBall hε, uIoc_subset_uIcc ht⟩
      exact (hHd _ hp).comp_hasDerivAt (f := fun ε => (ε, t)) ε
        ((hasDerivAt_id ε).prodMk (hasDerivAt_const ε t)))
  have haction : (fun ε => L.action a b (y ε)) =ᶠ[𝓝 0] fun ε => ∫ t in a..b, H (ε, t) := by
    filter_upwards [ball_mem_nhds (0 : ℝ) hδ] with ε hε
    refine intervalIntegral.integral_congr fun t ht => ?_
    have hp : (ε, t) ∈ W := (htube ⟨ball_subset_closedBall hε, ht⟩).1
    change L.toFun t (y ε t) (deriv (y ε) t) = L.toFun t (y ε t) (D (ε, t))
    rw [(htime (ε, t) hp).deriv]
  refine (hder.2.congr_of_eventuallyEq haction).congr_deriv ?_
  refine intervalIntegral.integral_congr fun t ht => ?_
  have h0V : ((0 : ℝ), t) ∈ V := htube ⟨mem_closedBall_self hδ.le, ht⟩
  have h0W : ((0 : ℝ), t) ∈ W := h0V.1
  -- the variation and its time derivative
  have hvar : ∀ᶠ r in 𝓝 t, deriv (fun ε => y ε r) 0 = fderiv ℝ Y (0, r) (1, 0) := by
    have : ∀ᶠ r in 𝓝 t, ((0 : ℝ), r) ∈ W :=
      (hW.preimage (continuous_const.prodMk continuous_id)).mem_nhds h0W
    filter_upwards [this] with r hr
    exact (heps (0, r) hr).deriv
  have hY2 : DifferentiableAt ℝ (fderiv ℝ Y) (0, t) :=
    ((hYat _ h0W).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hmixed : HasDerivAt (fun r => deriv (fun ε => y ε r) 0) (fderiv ℝ D (0, t) (1, 0)) t := by
    have h1 : HasDerivAt (fun r => fderiv ℝ Y (0, r) (1, 0))
        (fderiv ℝ (fderiv ℝ Y) (0, t) (0, 1) (1, 0)) t := by
      have h := (hY2.hasFDerivAt.comp_hasDerivAt (f := fun r => ((0 : ℝ), r)) t
        ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t))).clm_apply
        (hasDerivAt_const t ((1 : ℝ), (0 : ℝ)))
      simpa using h
    have h2 : fderiv ℝ D (0, t) (1, 0) = fderiv ℝ (fderiv ℝ Y) (0, t) (0, 1) (1, 0) := by
      have h : HasFDerivAt D ((fderiv ℝ (fderiv ℝ Y) (0, t)).flip (0, 1)) (0, t) := by
        have h := hY2.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) ((0 : ℝ), t))
        simpa using h
      rw [h.fderiv, ContinuousLinearMap.flip_apply]
      exact (hYat _ h0W).isSymmSndFDerivAt (by simp) (1, 0) (0, 1)
    rw [h2]
    exact h1.congr_of_eventuallyEq hvar
  have hG : HasFDerivAt G ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((fderiv ℝ Y (0, t)).prod (fderiv ℝ D (0, t)))) (0, t) :=
    hasFDerivAt_snd.prodMk ((hYd _ h0W).prodMk
      ((hD1.contDiffAt (hW.mem_nhds h0W)).differentiableAt one_ne_zero).hasFDerivAt)
  have hLd : DifferentiableAt ℝ Lf (G (0, t)) :=
    (L.contDiffAt h0V.2).differentiableAt two_ne_zero
  have hchain : fderiv ℝ H (0, t) (1, 0)
      = fderiv ℝ Lf (G (0, t)) (0, fderiv ℝ Y (0, t) (1, 0), fderiv ℝ D (0, t) (1, 0)) := by
    have h : HasFDerivAt H _ (0, t) := hLd.hasFDerivAt.comp (0, t) hG
    rw [h.fderiv]
    rfl
  have hstate : (t, y 0 t, deriv (y 0) t) = G (0, t) := by
    rw [(htime (0, t) h0W).deriv]
    rfl
  have hL0 : (t, y 0 t, deriv (y 0) t) ∈ L.domain := hmem t ht
  change fderiv ℝ H (0, t) (1, 0) = _
  rw [hchain, L.force_eq_fderiv_comp hL0, L.momentum_eq_fderiv_comp hL0, hstate, hmixed.deriv,
    (heps (0, t) h0W).deriv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.inl_apply, ← hLf]
  rw [← map_add]
  congr 1
  simp

end PhysicsMath.ClassicalMechanics.RigidBodies
