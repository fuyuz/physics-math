module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Optics.Rays.Basic

/-!
# The eikonal equation and the principle of least time

A function `S` with `|∇S| = n` is a phase of geometrical optics (an eikonal). The curves
`r' = ∇S(r)` are rays, their optical length is the difference of `S` at their ends, and no curve
with the same ends that stays where `S` is defined has a smaller optical length.

## Physical assumptions
Geometrical optics in an isotropic medium: the **eikonal equation** `|∇S| = n` is an input. It is
the leading order of the wave equation for short waves (`Rays/Transport.lean`).

Not covered: the existence of solutions of the eikonal equation, caustics.

## Main definitions
- `IsEikonalOn`: the eikonal equation

## Main results
- `IsEikonalOn.isRayOn`: the curves `r' = ∇S(r)` are rays
- `IsEikonalOn.opticalLength_eq`: their optical length is the difference of `S`
- `IsEikonalOn.opticalLength_le`: no other curve with the same ends is shorter

## References
- M. Born, E. Wolf, *Principles of Optics*, 7th ed., Cambridge University Press (1999)
-/

@[expose] public section

open Set Filter MeasureTheory intervalIntegral PhysicsMath.Mathematics
open scoped RealInnerProductSpace Gradient Topology ContDiff

namespace PhysicsMath.Optics.Rays

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- `S` solves the **eikonal equation** `|∇S| = n` on the open set `U`, where `n > 0`. -/
structure IsEikonalOn (n S : E → ℝ) (U : Set E) : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen U
  /-- The phase is twice continuously differentiable. -/
  contDiffOn : ContDiffOn ℝ 2 S U
  /-- The index of refraction is positive. -/
  index_pos : ∀ x ∈ U, 0 < n x
  /-- The **eikonal equation**. -/
  norm_gradient : ∀ x ∈ U, ‖gradient S x‖ = n x

variable {n S : E → ℝ} {U : Set E} {s : Set ℝ} {r : ℝ → E}

theorem IsEikonalOn.differentiableAt (h : IsEikonalOn n S U) {x : E} (hx : x ∈ U) :
    DifferentiableAt ℝ S x :=
  (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hx)).differentiableAt two_ne_zero

/-- The index is differentiable, and `n∇n = D(∇S) ∇S`. -/
theorem IsEikonalOn.smul_gradient (h : IsEikonalOn n S U) {x : E} (hx : x ∈ U) :
    DifferentiableAt ℝ n x ∧ n x • gradient n x = fderiv ℝ (gradient S) x (gradient S x) := by
  have hS : ContDiffAt ℝ 2 S x := h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hx)
  have hg := (hasFDerivAt_gradient hS).differentiableAt
  have hne : gradient S x ≠ 0 := by
    rw [← norm_ne_zero_iff, h.norm_gradient x hx]
    exact (h.index_pos x hx).ne'
  have hev : n =ᶠ[𝓝 x] fun y => ‖gradient S y‖ := by
    filter_upwards [h.isOpen.mem_nhds hx] with y hy
    exact (h.norm_gradient y hy).symm
  have hn : DifferentiableAt ℝ n x := (hg.norm ℝ hne).congr_of_eventuallyEq hev
  refine ⟨hn, ext_inner_right ℝ fun v => ?_⟩
  have h1 : HasFDerivAt (fun y => ‖gradient S y‖) (fderiv ℝ n x) x :=
    hn.hasFDerivAt.congr_of_eventuallyEq hev.symm
  have h2 := (hasFDerivAt_norm_of_ne_zero hne).comp x hg.hasFDerivAt
  have h3 := congrArg (fun L : E →L[ℝ] ℝ => L v) (h1.unique h2)
  simp only [ContinuousLinearMap.comp_apply, smul_apply, coe_innerSL_apply, smul_eq_mul,
    h.norm_gradient x hx] at h3
  have hsymm := (hS.isSymmSndFDerivAt (by simp)) v (gradient S x)
  rw [real_inner_smul_left, inner_gradient, h3, mul_inv_cancel_left₀ (h.index_pos x hx).ne',
    real_inner_comm, inner_fderiv_gradient hS, inner_fderiv_gradient hS, hsymm]

/-- **The curves `r' = ∇S(r)` are rays**, with `|r'| = n`. -/
theorem IsEikonalOn.isRayOn (h : IsEikonalOn n S U) (hs : IsOpen s) (hrU : ∀ t ∈ s, r t ∈ U)
    (hr : ∀ t ∈ s, HasDerivAt r (gradient S (r t)) t) :
    IsRayOn n s r ∧ ∀ t ∈ s, ‖deriv r t‖ = n (r t) := by
  have hg : ContDiffOn ℝ 1 (gradient S) U := contDiffOn_gradient h.isOpen h.contDiffOn
  have hd : ∀ t ∈ s, deriv r t = gradient S (r t) := fun t ht => (hr t ht).deriv
  have hrd : DifferentiableOn ℝ r s := fun t ht => (hr t ht).differentiableAt.differentiableWithinAt
  have hr1 : ContDiffOn ℝ 1 r s := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hs]
    refine ⟨hrd, by simp, contDiffOn_zero.2 ?_⟩
    exact (hg.continuousOn.comp hrd.continuousOn hrU).congr hd
  have hr2 : ContDiffOn ℝ 2 r s := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hs]
    exact ⟨hrd, by simp, (hg.comp hr1 hrU).congr hd⟩
  have hv : ∀ t ∈ s, ‖deriv r t‖ = n (r t) := fun t ht => by
    rw [hd t ht, h.norm_gradient _ (hrU t ht)]
  refine ⟨(isRayOn_iff_of_norm_deriv_eq hs hr2 (fun t ht => (h.smul_gradient (hrU t ht)).1)
    (fun t ht => h.index_pos _ (hrU t ht)) hv).2 fun t ht => ?_, hv⟩
  have hgd : DifferentiableAt ℝ (gradient S) (r t) :=
    (hg.contDiffAt (h.isOpen.mem_nhds (hrU t ht))).differentiableAt one_ne_zero
  have hcomp := hgd.hasFDerivAt.comp_hasDerivAt t (hr t ht)
  rw [(h.smul_gradient (hrU t ht)).2]
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hs.mem_nhds ht] with w hw
  exact hd w hw

/-- The change of `S` along a curve is the integral of `⟨∇S, r'⟩`. -/
theorem IsEikonalOn.integral_inner_gradient (h : IsEikonalOn n S U) {q q' : ℝ → E} {a b : ℝ}
    (hq : ∀ t ∈ uIcc a b, HasDerivAt q (q' t) t) (hq' : ContinuousOn q' (uIcc a b))
    (hqU : ∀ t ∈ uIcc a b, q t ∈ U) :
    IntervalIntegrable (fun t => ⟪gradient S (q t), q' t⟫) volume a b ∧
      ∫ t in a..b, ⟪gradient S (q t), q' t⟫ = S (q b) - S (q a) := by
  have hg : ContDiffOn ℝ 1 (gradient S) U := contDiffOn_gradient h.isOpen h.contDiffOn
  have hqc : ContinuousOn q (uIcc a b) := fun t ht => (hq t ht).continuousAt.continuousWithinAt
  have hi : IntervalIntegrable (fun t => ⟪gradient S (q t), q' t⟫) volume a b :=
    ((hg.continuousOn.comp hqc hqU).inner hq').intervalIntegrable
  refine ⟨hi, integral_eq_sub_of_hasDerivAt (f := fun t => S (q t)) (fun t ht => ?_) hi⟩
  have h1 := (h.differentiableAt (hqU t ht)).hasFDerivAt.comp_hasDerivAt t (hq t ht)
  rwa [inner_gradient]

/-- **The optical length** of a curve `r' = ∇S(r)` is the difference of `S` at its ends. -/
theorem IsEikonalOn.opticalLength_eq (h : IsEikonalOn n S U) {a b : ℝ}
    (hrU : ∀ t ∈ uIcc a b, r t ∈ U) (hr : ∀ t ∈ uIcc a b, HasDerivAt r (gradient S (r t)) t) :
    ∫ t in a..b, n (r t) * ‖deriv r t‖ = S (r b) - S (r a) := by
  have hg : ContDiffOn ℝ 1 (gradient S) U := contDiffOn_gradient h.isOpen h.contDiffOn
  have hrc : ContinuousOn r (uIcc a b) := fun t ht => (hr t ht).continuousAt.continuousWithinAt
  rw [← (h.integral_inner_gradient (q' := fun t => gradient S (r t)) hr
    (hg.continuousOn.comp hrc hrU) hrU).2]
  refine intervalIntegral.integral_congr fun t ht => ?_
  simp only [(hr t ht).deriv, h.norm_gradient _ (hrU t ht), real_inner_self_eq_norm_sq, sq]

/-- **The principle of least time**: a curve `r' = ∇S(r)` is not longer, in optical length, than
any continuously differentiable curve `q` with the same ends that stays in the domain of `S`. -/
theorem IsEikonalOn.opticalLength_le (h : IsEikonalOn n S U) {a b c d : ℝ} (hcd : c ≤ d)
    (hrU : ∀ t ∈ uIcc a b, r t ∈ U) (hr : ∀ t ∈ uIcc a b, HasDerivAt r (gradient S (r t)) t)
    {q q' : ℝ → E} (hqU : ∀ t ∈ uIcc c d, q t ∈ U) (hq : ∀ t ∈ uIcc c d, HasDerivAt q (q' t) t)
    (hq' : ContinuousOn q' (uIcc c d)) (hc : q c = r a) (hd : q d = r b) :
    ∫ t in a..b, n (r t) * ‖deriv r t‖ ≤ ∫ t in c..d, n (q t) * ‖deriv q t‖ := by
  have hg : ContDiffOn ℝ 1 (gradient S) U := contDiffOn_gradient h.isOpen h.contDiffOn
  have hqc : ContinuousOn q (uIcc c d) := fun t ht => (hq t ht).continuousAt.continuousWithinAt
  have h1 := h.integral_inner_gradient hq hq' hqU
  have hi : IntervalIntegrable (fun t => n (q t) * ‖deriv q t‖) volume c d := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (((hg.continuousOn.comp hqc hqU).norm).mul hq'.norm).congr fun t ht => ?_
    simp only [Pi.mul_apply, Function.comp_apply, h.norm_gradient _ (hqU t ht),
      (hq t ht).deriv]
  rw [h.opticalLength_eq hrU hr, ← hc, ← hd, ← h1.2]
  refine integral_mono_on hcd h1.1 hi fun t ht => ?_
  have ht' : t ∈ uIcc c d := by rwa [uIcc_of_le hcd]
  rw [(hq t ht').deriv, ← h.norm_gradient _ (hqU t ht')]
  exact real_inner_le_norm _ _

end PhysicsMath.Optics.Rays
