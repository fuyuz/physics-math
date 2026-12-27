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
- `contDiff_momentum_path`: the momentum along a `C²` path is `C¹`
- `continuous_force_path`: the force along a `C¹` path is continuous
- `hasDerivAt_action`: `d/dε S[x + ε η] = ∫ (∂L/∂x) η + (∂L/∂v) η' dt` at `ε = 0`

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §2
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace PhysicsMath.ClassicalMechanics.Lagrangian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The momentum is the derivative of `L(t, x, v)`, as a function of all three variables, in the
direction of the velocity. -/
theorem momentum_eq_fderiv_comp (L : Lagrangian E) (t : ℝ) (x v : E) :
    L.momentum t x v =
      (fderiv ℝ (fun p : ℝ × E × E => L.toFun p.1 p.2.1 p.2.2) (t, x, v)).comp
        ((ContinuousLinearMap.inr ℝ ℝ (E × E)).comp (ContinuousLinearMap.inr ℝ E E)) := by
  have hL := ((L.contDiff.differentiable (by norm_num)) (t, x, v)).hasFDerivAt
  have hi : HasFDerivAt (fun w : E => (t, x, w))
      ((ContinuousLinearMap.inr ℝ ℝ (E × E)).comp (ContinuousLinearMap.inr ℝ E E)) v :=
    (hasFDerivAt_prodMk_right t (x, v)).comp v (hasFDerivAt_prodMk_right x v)
  exact (hL.comp v hi).fderiv

/-- The force is the derivative of `L(t, x, v)`, as a function of all three variables, in the
direction of the position. -/
theorem force_eq_fderiv_comp (L : Lagrangian E) (t : ℝ) (x v : E) :
    L.force t x v =
      (fderiv ℝ (fun p : ℝ × E × E => L.toFun p.1 p.2.1 p.2.2) (t, x, v)).comp
        ((ContinuousLinearMap.inr ℝ ℝ (E × E)).comp (ContinuousLinearMap.inl ℝ E E)) := by
  have hL := ((L.contDiff.differentiable (by norm_num)) (t, x, v)).hasFDerivAt
  have hi : HasFDerivAt (fun y : E => (t, y, v))
      ((ContinuousLinearMap.inr ℝ ℝ (E × E)).comp (ContinuousLinearMap.inl ℝ E E)) x :=
    (hasFDerivAt_prodMk_right t (x, v)).comp x (hasFDerivAt_prodMk_left x v)
  exact (hL.comp x hi).fderiv

/-- Along a twice continuously differentiable path, the momentum is continuously
differentiable in time. -/
theorem contDiff_momentum_path (L : Lagrangian E) {x : ℝ → E} (hx : ContDiff ℝ 2 x) :
    ContDiff ℝ 1 fun t => L.momentum t (x t) (deriv x t) := by
  have hx1 : ContDiff ℝ 1 x := hx.of_le (by norm_num)
  have hv : ContDiff ℝ 1 (deriv x) := hx.deriv'
  have hpath : ContDiff ℝ 1 fun t => (t, x t, deriv x t) := contDiff_id.prodMk (hx1.prodMk hv)
  have hdL : ContDiff ℝ 1 (fderiv ℝ fun p : ℝ × E × E => L.toFun p.1 p.2.1 p.2.2) :=
    L.contDiff.fderiv_right (by norm_num)
  simp only [momentum_eq_fderiv_comp]
  exact (hdL.comp hpath).clm_comp contDiff_const

/-- Along a continuously differentiable path, the force is continuous in time. -/
theorem continuous_force_path (L : Lagrangian E) {x : ℝ → E} (hx : ContDiff ℝ 1 x) :
    Continuous fun t => L.force t (x t) (deriv x t) := by
  have hv : Continuous (deriv x) := hx.continuous_deriv le_rfl
  have hpath : Continuous fun t => (t, x t, deriv x t) :=
    continuous_id.prodMk (hx.continuous.prodMk hv)
  have hdL : Continuous (fderiv ℝ fun p : ℝ × E × E => L.toFun p.1 p.2.1 p.2.2) :=
    L.contDiff.continuous_fderiv (by norm_num)
  simp only [force_eq_fderiv_comp]
  exact (hdL.comp hpath).clm_comp continuous_const

/-- **First variation of the action**: the derivative of `ε ↦ S[x + ε η]` at `ε = 0` is
`∫ (∂L/∂x) η + (∂L/∂v) η' dt`. The variation `η` need not vanish at the end points. -/
theorem hasDerivAt_action (L : Lagrangian E) {x η : ℝ → E} (hx : ContDiff ℝ 1 x)
    (hη : ContDiff ℝ 1 η) (a b : ℝ) :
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
  have hDc : Continuous fun q : ℝ × ℝ => D q.1 q.2 := by
    have hdL : Continuous (fderiv ℝ Lf) := L.contDiff.continuous_fderiv (by norm_num)
    exact (hdL.comp hPc).clm_apply (by fun_prop)
  have hFc : ∀ ε, Continuous fun t => Lf (P ε t) := fun ε =>
    L.contDiff.continuous.comp (hPc.comp (Continuous.prodMk_right ε))
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℝ) 1).prod
    (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn hDc.continuousOn
  have hderiv : ∀ ε t, HasDerivAt (fun ε => Lf (P ε t)) (D ε t) ε := by
    intro ε t
    have hL : HasFDerivAt Lf (fderiv ℝ Lf (P ε t)) (P ε t) :=
      ((L.contDiff.differentiable (by norm_num)) (P ε t)).hasFDerivAt
    have h1 : HasDerivAt (fun ε : ℝ => x t + ε • η t) (η t) ε := by
      simpa using ((hasDerivAt_id ε).smul_const (η t)).const_add (x t)
    have h2 : HasDerivAt (fun ε : ℝ => deriv x t + ε • deriv η t) (deriv η t) ε := by
      simpa using ((hasDerivAt_id ε).smul_const (deriv η t)).const_add (deriv x t)
    exact hL.comp_hasDerivAt ε ((hasDerivAt_const ε t).prodMk (h1.prodMk h2))
  have key := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℝ) (μ := volume) (a := a) (b := b) (F := fun ε t => Lf (P ε t)) (F' := D) (x₀ := 0)
    (bound := fun _ => C) (Metric.closedBall_mem_nhds 0 one_pos)
    (Filter.Eventually.of_forall fun ε => (hFc ε).aestronglyMeasurable)
    ((hFc 0).intervalIntegrable _ _)
    (hDc.comp (Continuous.prodMk_right 0)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ht ε hε => hC (ε, t) ⟨hε, uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t _ ε _ => hderiv ε t)).2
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
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hD, hP, zero_smul, add_zero, force_eq_fderiv_comp, momentum_eq_fderiv_comp,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk, zero_add, ← hLf]
  rw [hfun, ← hval]
  exact key

end PhysicsMath.ClassicalMechanics.Lagrangian
