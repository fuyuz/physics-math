module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import PhysicsMath.ClassicalMechanics.Lagrangian.Basic

/-!
# The first variation of the action

Differentiates the action `S[x + ε η]` with respect to `ε`. No physical assumption is used.

## Main results
- `eventually_variation_mem_domain`: on a bounded time interval, small variations of a path in the
  domain of `L` stay in the domain
- `contDiff_momentum_path`: the momentum along a `C²` path in the domain is `C¹`
- `continuous_force_path`: the force along a `C¹` path in the domain is continuous
- `hasDerivAt_action`: `d/dε S[x + ε η] = ∫ (∂L/∂x) η + (∂L/∂v) η' dt` at `ε = 0`

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §2
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval Topology

namespace PhysicsMath.ClassicalMechanics.Lagrangian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The momentum is the derivative of `L(t, x, v)`, as a function of all three variables, in the
direction of the velocity. -/
theorem momentum_eq_fderiv_comp (L : Lagrangian E) {t : ℝ} {x v : E}
    (h : (t, x, v) ∈ L.domain) :
    L.momentum t x v =
      (fderiv ℝ (fun p : ℝ × E × E => L.toFun p.1 p.2.1 p.2.2) (t, x, v)).comp
        ((ContinuousLinearMap.inr ℝ ℝ (E × E)).comp (ContinuousLinearMap.inr ℝ E E)) := by
  have hL := ((L.contDiffAt h).differentiableAt two_ne_zero).hasFDerivAt
  have hi : HasFDerivAt (fun w : E => (t, x, w))
      ((ContinuousLinearMap.inr ℝ ℝ (E × E)).comp (ContinuousLinearMap.inr ℝ E E)) v :=
    (hasFDerivAt_prodMk_right t (x, v)).comp v (hasFDerivAt_prodMk_right x v)
  exact (hL.comp v hi).fderiv

/-- The force is the derivative of `L(t, x, v)`, as a function of all three variables, in the
direction of the position. -/
theorem force_eq_fderiv_comp (L : Lagrangian E) {t : ℝ} {x v : E} (h : (t, x, v) ∈ L.domain) :
    L.force t x v =
      (fderiv ℝ (fun p : ℝ × E × E => L.toFun p.1 p.2.1 p.2.2) (t, x, v)).comp
        ((ContinuousLinearMap.inr ℝ ℝ (E × E)).comp (ContinuousLinearMap.inl ℝ E E)) := by
  have hL := ((L.contDiffAt h).differentiableAt two_ne_zero).hasFDerivAt
  have hi : HasFDerivAt (fun y : E => (t, y, v))
      ((ContinuousLinearMap.inr ℝ ℝ (E × E)).comp (ContinuousLinearMap.inl ℝ E E)) x :=
    (hasFDerivAt_prodMk_right t (x, v)).comp x (hasFDerivAt_prodMk_left x v)
  exact (hL.comp x hi).fderiv

/-- Along a twice continuously differentiable path in the domain, the momentum is continuously
differentiable in time. -/
theorem contDiff_momentum_path (L : Lagrangian E) {x : ℝ → E} (hx : ContDiff ℝ 2 x)
    (hmem : ∀ t, (t, x t, deriv x t) ∈ L.domain) :
    ContDiff ℝ 1 fun t => L.momentum t (x t) (deriv x t) := by
  have hx1 : ContDiff ℝ 1 x := hx.of_le (by norm_num)
  have hv : ContDiff ℝ 1 (deriv x) := hx.deriv'
  have hpath : ContDiff ℝ 1 fun t => (t, x t, deriv x t) := contDiff_id.prodMk (hx1.prodMk hv)
  have hdL : ContDiffOn ℝ 1 (fderiv ℝ fun p : ℝ × E × E => L.toFun p.1 p.2.1 p.2.2) L.domain :=
    L.contDiffOn.fderiv_of_isOpen L.isOpen_domain (by norm_num)
  simp only [fun t => L.momentum_eq_fderiv_comp (hmem t)]
  exact (hdL.comp_contDiff hpath hmem).clm_comp contDiff_const

/-- Along a continuously differentiable path in the domain, the force is continuous in time. -/
theorem continuous_force_path (L : Lagrangian E) {x : ℝ → E} (hx : ContDiff ℝ 1 x)
    (hmem : ∀ t, (t, x t, deriv x t) ∈ L.domain) :
    Continuous fun t => L.force t (x t) (deriv x t) := by
  have hv : Continuous (deriv x) := hx.continuous_deriv le_rfl
  have hpath : Continuous fun t => (t, x t, deriv x t) :=
    continuous_id.prodMk (hx.continuous.prodMk hv)
  have hdL : ContinuousOn (fderiv ℝ fun p : ℝ × E × E => L.toFun p.1 p.2.1 p.2.2) L.domain :=
    L.contDiffOn.continuousOn_fderiv_of_isOpen L.isOpen_domain (by norm_num)
  simp only [fun t => L.force_eq_fderiv_comp (hmem t)]
  exact (hdL.comp_continuous hpath hmem).clm_comp continuous_const

/-- If the path `x` is in the domain of `L` during `[a, b]`, then so is every varied path
`x + ε η` with `ε` small enough. -/
theorem eventually_variation_mem_domain (L : Lagrangian E) {x η : ℝ → E} (hx : ContDiff ℝ 1 x)
    (hη : ContDiff ℝ 1 η) {a b : ℝ} (hmem : ∀ t ∈ uIcc a b, (t, x t, deriv x t) ∈ L.domain) :
    ∀ᶠ ε : ℝ in 𝓝 0, ∀ t ∈ uIcc a b,
      (t, x t + ε • η t, deriv x t + ε • deriv η t) ∈ L.domain := by
  have hx' : Continuous (deriv x) := hx.continuous_deriv le_rfl
  have hη' : Continuous (deriv η) := hη.continuous_deriv le_rfl
  have hxc : Continuous x := hx.continuous
  have hηc : Continuous η := hη.continuous
  refine isCompact_uIcc.eventually_forall_of_forall_eventually fun t ht => ?_
  have hP : Continuous fun q : ℝ × ℝ =>
      (q.2, x q.2 + q.1 • η q.2, deriv x q.2 + q.1 • deriv η q.2) := by
    fun_prop
  exact (L.isOpen_domain.preimage hP).mem_nhds (by simpa using hmem t ht)

/-- **First variation of the action**: the derivative of `ε ↦ S[x + ε η]` at `ε = 0` is
`∫ (∂L/∂x) η + (∂L/∂v) η' dt`, if the path is in the domain of `L` during `[a, b]`. The variation
`η` need not vanish at the end points. -/
theorem hasDerivAt_action (L : Lagrangian E) {x η : ℝ → E} (hx : ContDiff ℝ 1 x)
    (hη : ContDiff ℝ 1 η) (a b : ℝ)
    (hmem : ∀ t ∈ uIcc a b, (t, x t, deriv x t) ∈ L.domain) :
    HasDerivAt (fun ε : ℝ => L.action a b fun t => x t + ε • η t)
      (∫ t in a..b, (L.force t (x t) (deriv x t) (η t)
        + L.momentum t (x t) (deriv x t) (deriv η t))) 0 := by
  set Lf : ℝ × E × E → ℝ := fun p => L.toFun p.1 p.2.1 p.2.2 with hLf
  set P : ℝ → ℝ → ℝ × E × E :=
    fun ε t => (t, x t + ε • η t, deriv x t + ε • deriv η t) with hP
  set D : ℝ → ℝ → ℝ := fun ε t => fderiv ℝ Lf (P ε t) (0, η t, deriv η t) with hD
  have hx' : Continuous (deriv x) := hx.continuous_deriv le_rfl
  have hη' : Continuous (deriv η) := hη.continuous_deriv le_rfl
  have hxc : Continuous x := hx.continuous
  have hηc : Continuous η := hη.continuous
  have hPc : Continuous fun q : ℝ × ℝ => P q.1 q.2 := by
    simp only [hP]
    fun_prop
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (L.eventually_variation_mem_domain hx hη hmem)
  set K : Set (ℝ × ℝ) := Metric.closedBall 0 δ ×ˢ uIcc a b with hK
  have hKmem : MapsTo (fun q : ℝ × ℝ => P q.1 q.2) K L.domain := fun q hq => hball hq.1 q.2 hq.2
  have hDc : ContinuousOn (fun q : ℝ × ℝ => D q.1 q.2) K := by
    have hdL : ContinuousOn (fderiv ℝ Lf) L.domain :=
      L.contDiffOn.continuousOn_fderiv_of_isOpen L.isOpen_domain (by norm_num)
    exact (hdL.comp hPc.continuousOn hKmem).clm_apply (Continuous.continuousOn (by fun_prop))
  have hFc : ∀ ε ∈ Metric.closedBall (0 : ℝ) δ, ContinuousOn (fun t => Lf (P ε t)) (uIcc a b) :=
    fun ε hε => L.contDiffOn.continuousOn.comp (hPc.comp (Continuous.prodMk_right ε)).continuousOn
      fun t ht => hball hε t ht
  have h0 : (0 : ℝ) ∈ Metric.closedBall (0 : ℝ) δ := Metric.mem_closedBall_self hδ.le
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℝ) δ).prod
    (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn hDc
  have hderiv : ∀ ε ∈ Metric.closedBall (0 : ℝ) δ, ∀ t ∈ uIcc a b,
      HasDerivAt (fun ε => Lf (P ε t)) (D ε t) ε := by
    intro ε hε t ht
    have hL : HasFDerivAt Lf (fderiv ℝ Lf (P ε t)) (P ε t) :=
      ((L.contDiffAt (hball hε t ht)).differentiableAt two_ne_zero).hasFDerivAt
    have h1 : HasDerivAt (fun ε : ℝ => x t + ε • η t) (η t) ε := by
      simpa using ((hasDerivAt_id ε).smul_const (η t)).const_add (x t)
    have h2 : HasDerivAt (fun ε : ℝ => deriv x t + ε • deriv η t) (deriv η t) ε := by
      simpa using ((hasDerivAt_id ε).smul_const (deriv η t)).const_add (deriv x t)
    exact hL.comp_hasDerivAt ε ((hasDerivAt_const ε t).prodMk (h1.prodMk h2))
  have hmeas : ∀ g : ℝ → ℝ, ContinuousOn g (uIcc a b) →
      AEStronglyMeasurable g (volume.restrict (uIoc a b)) := fun g hg =>
    (hg.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  have key := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℝ) (μ := volume) (a := a) (b := b) (F := fun ε t => Lf (P ε t)) (F' := D) (x₀ := 0)
    (bound := fun _ => C) (Metric.closedBall_mem_nhds 0 hδ)
    (Filter.eventually_of_mem (Metric.closedBall_mem_nhds 0 hδ) fun ε hε => hmeas _ (hFc ε hε))
    (hFc 0 h0).intervalIntegrable
    (hmeas _ (hDc.comp (Continuous.prodMk_right (0 : ℝ)).continuousOn fun t ht => ⟨h0, ht⟩))
    (Filter.Eventually.of_forall fun t ht ε hε => hC (ε, t) ⟨hε, uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t ht ε hε => hderiv ε hε t (uIoc_subset_uIcc ht))).2
  have hfun : (fun ε : ℝ => L.action a b fun t => x t + ε • η t)
      = fun ε => ∫ t in a..b, Lf (P ε t) := by
    funext ε
    refine intervalIntegral.integral_congr fun t _ => ?_
    have h : HasDerivAt (fun s => x s + ε • η s) (deriv x t + ε • deriv η t) t :=
      ((hx.differentiable one_ne_zero) t).hasDerivAt.add
        (((hη.differentiable one_ne_zero) t).hasDerivAt.const_smul ε)
    simp only [hLf, hP, h.deriv]
  have hval : (∫ t in a..b, D 0 t) = ∫ t in a..b, (L.force t (x t) (deriv x t) (η t)
      + L.momentum t (x t) (deriv x t) (deriv η t)) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    simp only [hD, hP, zero_smul, add_zero, L.force_eq_fderiv_comp (hmem t ht),
      L.momentum_eq_fderiv_comp (hmem t ht),
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk, zero_add, ← hLf]
  rw [hfun, ← hval]
  exact key

end PhysicsMath.ClassicalMechanics.Lagrangian
