module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import PhysicsMath.ClassicalMechanics.Lagrangian.FirstVariation
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import PhysicsMath.Mathematics.SegmentParametricDeriv

/-!
# The first variation of the action along a family of paths

`Lagrangian/FirstVariation.lean` differentiates the action along the variations `x + ε η`.
Variations by rigid motions are not of this form, so here the action is differentiated along an
arbitrary family `ε ↦ y ε` of paths that is `C²` jointly in `ε` and the time. The result is the same
integral with the variation `δ t = ∂y/∂ε` at `ε = 0` in place of `η`. No physics is used in this
file.

## Main results
- `hasDerivAt_action_family`: the first variation along a family of paths

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §2
-/

@[expose] public section

open MeasureTheory Set Metric
open scoped Topology

namespace PhysicsMath.ClassicalMechanics.RigidBodies

open Mathematics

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
  set D : ℝ × ℝ → F := fun p => fderiv ℝ Y p (0, 1) with hDdef
  set G : ℝ × ℝ → ℝ × F × F := fun p => (p.2, Y p, D p) with hGdef
  have hYd : ∀ p ∈ W, HasFDerivAt Y (fderiv ℝ Y p) p := fun p hp =>
    ((hy.contDiffAt (hW.mem_nhds hp)).differentiableAt two_ne_zero).hasFDerivAt
  have hD1 : ContDiffOn ℝ 1 D W :=
    (hy.fderiv_of_isOpen hW (by norm_num)).clm_apply contDiffOn_const
  have hG1 : ContDiffOn ℝ 1 G W :=
    contDiffOn_snd.prodMk ((hy.of_le (by norm_num)).prodMk hD1)
  -- the time derivative of `y`
  have htime : ∀ p ∈ W, HasDerivAt (y p.1) (D p) p.2 := fun p hp =>
    (hYd p hp).comp_hasDerivAt (f := fun r => (p.1, r)) p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  -- the states that `L` describes
  set V : Set (ℝ × ℝ) := W ∩ G ⁻¹' L.domain with hVdef
  have hV : IsOpen V := hG1.continuousOn.isOpen_inter_preimage hW L.isOpen_domain
  have hKV : ∀ t ∈ uIcc a b, ((0 : ℝ), t) ∈ V := fun t ht => by
    refine ⟨hab t ht, ?_⟩
    change (t, y 0 t, D (0, t)) ∈ L.domain
    rw [← (htime (0, t) (hab t ht)).deriv]
    exact hmem t ht
  set H : ℝ × ℝ → ℝ := fun p => L.toFun p.2 (Y p) (D p) with hHdef
  have hH1 : ContDiffOn ℝ 1 H V :=
    (L.contDiffOn.of_le (by norm_num)).comp (hG1.mono inter_subset_left) fun p hp => hp.2
  have haction : (fun ε => L.action a b (y ε)) =ᶠ[𝓝 0] fun ε => ∫ t in a..b, H (ε, t) := by
    have near : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ t ∈ uIcc a b, (ε, t) ∈ W :=
      isCompact_uIcc.eventually_forall_of_forall_eventually fun t ht =>
        hW.mem_nhds (hab t ht)
    filter_upwards [near] with ε hε
    refine intervalIntegral.integral_congr fun t ht => ?_
    change L.toFun t (y ε t) (deriv (y ε) t) = L.toFun t (y ε t) (D (ε, t))
    rw [(htime (ε, t) (hε t ht)).deriv]
  refine ((hasDerivAt_intervalIntegral_of_contDiffOn hV hH1 hKV).congr_of_eventuallyEq
    haction).congr_deriv (intervalIntegral.integral_congr fun t ht => ?_)
  have h0V : ((0 : ℝ), t) ∈ V := hKV t ht
  have h0W : ((0 : ℝ), t) ∈ W := h0V.1
  have hL0 : (t, y 0 t, deriv (y 0) t) ∈ L.domain := hmem t ht
  -- the derivatives of the position and the velocity with respect to the parameter
  have heps : ∀ p ∈ W, HasDerivAt (fun ε => y ε p.2) (fderiv ℝ Y p (1, 0)) p.1 := fun p hp =>
    (hYd p hp).comp_hasDerivAt (f := fun ε => (ε, p.2)) p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have hpos : HasDerivAt (fun ε => y ε t) (deriv (fun ε => y ε t) 0) 0 :=
    (heps (0, t) h0W).differentiableAt.hasDerivAt
  have hY2 : HasFDerivAt (fderiv ℝ Y) (fderiv ℝ (fderiv ℝ Y) (0, t)) (0, t) :=
    (((hy.contDiffAt (hW.mem_nhds h0W)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt
  have hvel : HasDerivAt (fun ε => D (ε, t)) (fderiv ℝ (fderiv ℝ Y) (0, t) (1, 0) (0, 1)) 0 := by
    have h := (hY2.comp_hasDerivAt (f := fun ε => (ε, t)) 0
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 t))).clm_apply
      (hasDerivAt_const (0 : ℝ) ((0 : ℝ), (1 : ℝ)))
    simpa using h
  -- the derivatives in the parameter and in the time commute
  have hmixed : HasDerivAt (fun r => deriv (fun ε => y ε r) 0)
      (fderiv ℝ (fderiv ℝ Y) (0, t) (1, 0) (0, 1)) t := by
    have h := (hY2.comp_hasDerivAt (f := fun r => ((0 : ℝ), r)) t
      ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t))).clm_apply
      (hasDerivAt_const t ((1 : ℝ), (0 : ℝ)))
    have sym := (hy.contDiffAt (hW.mem_nhds h0W)).isSymmSndFDerivAt (by simp) (1, 0) (0, 1)
    rw [sym]
    refine (h.congr_of_eventuallyEq ?_).congr_deriv (by simp)
    have near : ∀ᶠ r in 𝓝 t, ((0 : ℝ), r) ∈ W :=
      (hW.preimage (continuous_const.prodMk continuous_id)).mem_nhds h0W
    filter_upwards [near] with r hr
    exact (heps (0, r) hr).deriv
  -- the chain rule
  have hstate : (t, y 0 t, deriv (y 0) t) = (t, y 0 t, D (0, t)) := by
    rw [(htime (0, t) h0W).deriv]
  have hchain : HasDerivAt (fun ε => H (ε, t))
      (fderiv ℝ (fun p : ℝ × F × F => L.toFun p.1 p.2.1 p.2.2) (t, y 0 t, deriv (y 0) t)
        (0, deriv (fun ε => y ε t) 0, fderiv ℝ (fderiv ℝ Y) (0, t) (1, 0) (0, 1))) 0 := by
    have hLd := ((L.contDiffAt hL0).differentiableAt two_ne_zero).hasFDerivAt
    rw [hstate] at hLd ⊢
    exact hLd.comp_hasDerivAt (f := fun ε => (t, y ε t, D (ε, t))) 0
      ((hasDerivAt_const (0 : ℝ) t).prodMk (hpos.prodMk hvel))
  have hH0 : HasDerivAt (fun ε => H (ε, t)) (fderiv ℝ H (0, t) (1, 0)) 0 :=
    ((hH1.contDiffAt (hV.mem_nhds h0V)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
      (f := fun ε => (ε, t)) 0 ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 t))
  rw [hH0.unique hchain, L.force_eq_fderiv_comp hL0, L.momentum_eq_fderiv_comp hL0, hmixed.deriv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.inl_apply]
  rw [← map_add]
  congr 1
  simp

end PhysicsMath.ClassicalMechanics.RigidBodies
