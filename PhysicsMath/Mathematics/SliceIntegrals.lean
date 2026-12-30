module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import PhysicsMath.Mathematics.IntegrationByParts
public import PhysicsMath.Mathematics.RetardedPotential

/-!
# Integrals over the slices of `ℝ × ℝ³`

The integrals `∫ f(t, y) w(y) dy` of a function `f` on `ℝ × ℝ³` that vanishes outside a cylinder
`|y| ≤ R`, with a weight `w`: they can be differentiated in `t` under the integral sign, and the
space derivatives of `f` can be moved to the weight. Pure analysis; no physical assumption is used.

## Main definitions
- `sliceIntegral f w t = ∫ f(t, y) w(y) dy`

## Main results
- `hasDerivAt_sliceIntegral`, `contDiff_sliceIntegral`
- `sliceIntegral_partialDeriv_succ`: integration by parts
-/

@[expose] public section

open MeasureTheory Set Metric
open scoped ContDiff Topology

namespace PhysicsMath.Mathematics

variable {f : (Fin 4 → ℝ) → ℝ} {w : (Fin 3 → ℝ) → ℝ} {R : ℝ}

/-- The integral `∫ f(t, y) w(y) dy` over the slice of constant first coordinate `t`. -/
noncomputable def sliceIntegral (f : (Fin 4 → ℝ) → ℝ) (w : (Fin 3 → ℝ) → ℝ) (t : ℝ) : ℝ :=
  ∫ y, f (Fin.cons t y) * w y

theorem continuous_finCons_prod :
    Continuous fun p : ℝ × (Fin 3 → ℝ) => (Fin.cons p.1 p.2 : Fin 4 → ℝ) :=
  continuous_pi fun μ => by
    refine Fin.cases ?_ (fun i => ?_) μ
    · simpa using continuous_fst
    · simp only [Fin.cons_succ]
      fun_prop

theorem SpatiallySupported.apply_cons_eq_zero (hs : SpatiallySupported f R) (t : ℝ)
    {y : Fin 3 → ℝ} (hy : R < ‖y‖) : f (Fin.cons t y) = 0 := by
  refine hs _ ?_
  rw [Fin.tail_cons (α := fun _ => ℝ)]
  exact hy.trans_le (norm_le_radius y)

theorem SpatiallySupported.integrable_slice (hs : SpatiallySupported f R) (hf : Continuous f)
    (hw : Continuous w) (t : ℝ) : Integrable fun y => f (Fin.cons t y) * w y := by
  refine ((hf.comp (continuous_const.finCons continuous_id)).mul hw
    ).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Fin 3 → ℝ) R) fun y hy => ?_
  rw [mem_closedBall_zero_iff, not_le] at hy
  rw [Pi.mul_apply, Function.comp_apply, id_eq, hs.apply_cons_eq_zero t hy, zero_mul]

/-- The derivative in `t` can be taken under the integral sign. -/
theorem hasDerivAt_sliceIntegral (hf : ContDiff ℝ 1 f) (hs : SpatiallySupported f R)
    (hw : Continuous w) (t : ℝ) :
    HasDerivAt (sliceIntegral f w) (sliceIntegral (partialDeriv 0 f) w t) t := by
  have hd : Continuous (partialDeriv 0 f) := continuous_partialDeriv hf
  have hds := hs.partialDeriv 0
  have hline : ∀ (s : ℝ) (y : Fin 3 → ℝ),
      HasDerivAt (fun r => f (Fin.cons r y)) (partialDeriv 0 f (Fin.cons s y)) s := by
    intro s y
    have hc : HasDerivAt (fun r : ℝ => (Fin.cons r y : Fin 4 → ℝ)) (Pi.single 0 1) s := by
      refine hasDerivAt_pi.2 fun μ => ?_
      refine Fin.cases ?_ (fun i => ?_) μ
      · simp only [Fin.cons_zero, Pi.single_eq_same]
        exact hasDerivAt_id' s
      · simpa [Fin.succ_ne_zero] using hasDerivAt_const s (y i)
    exact (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s hc
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t 1).prod
    (isCompact_closedBall (0 : Fin 3 → ℝ) R)).exists_bound_of_continuousOn
    ((hd.comp continuous_finCons_prod).mul (hw.comp continuous_snd)).continuousOn
  have hbound : Integrable ((closedBall (0 : Fin 3 → ℝ) R).indicator fun _ => C) :=
    (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s y => f (Fin.cons s y) * w y)
    (F' := fun s y => partialDeriv 0 f (Fin.cons s y) * w y)
    (bound := (closedBall (0 : Fin 3 → ℝ) R).indicator fun _ => C)
    (ball_mem_nhds t one_pos)
    (Filter.Eventually.of_forall fun s =>
      (hs.integrable_slice hf.continuous hw s).aestronglyMeasurable)
    (hs.integrable_slice hf.continuous hw t) (hds.integrable_slice hd hw t).aestronglyMeasurable
    (ae_of_all _ fun y s hs' => ?_) hbound
    (ae_of_all _ fun y s _ => (hline s y).mul_const (w y))).2
  by_cases hy : y ∈ closedBall (0 : Fin 3 → ℝ) R
  · rw [indicator_of_mem hy]
    exact hC (s, y) ⟨ball_subset_closedBall hs', hy⟩
  · rw [indicator_of_notMem hy]
    rw [mem_closedBall_zero_iff, not_le] at hy
    rw [hds.apply_cons_eq_zero s hy, zero_mul, norm_zero]

/-- The slice integrals of a smooth function are smooth. -/
theorem contDiff_sliceIntegral (hf : ContDiff ℝ ∞ f) (hs : SpatiallySupported f R)
    (hw : Continuous w) : ContDiff ℝ ∞ (sliceIntegral f w) := by
  refine contDiff_infty.2 fun n => ?_
  induction n generalizing f with
  | zero =>
    have h : Differentiable ℝ (sliceIntegral f w) := fun t =>
      (hasDerivAt_sliceIntegral (contDiff_infty.1 hf 1) hs hw t).differentiableAt
    exact contDiff_zero.2 h.continuous
  | succ n ih =>
    have h := hasDerivAt_sliceIntegral (w := w) (contDiff_infty.1 hf 1) hs hw
    push_cast
    refine contDiff_succ_iff_deriv.2 ⟨fun t => (h t).differentiableAt, by simp, ?_⟩
    rw [funext fun t => (h t).deriv]
    exact ih (contDiff_partialDeriv (n := ∞) hf) (hs.partialDeriv 0)

/-- The space derivative of a slice. -/
theorem partialDeriv_slice (hf : Differentiable ℝ f) (t : ℝ) (i : Fin 3) (y : Fin 3 → ℝ) :
    partialDeriv i (fun z => f (Fin.cons t z)) y = partialDeriv i.succ f (Fin.cons t y) := by
  have h : HasFDerivAt (fun z : Fin 3 → ℝ => (Fin.cons t z : Fin 4 → ℝ)) spaceEmbedding y := by
    have e : (fun z : Fin 3 → ℝ => (Fin.cons t z : Fin 4 → ℝ))
        = fun z => spaceEmbedding z + Fin.cons t 0 := by
      funext z μ
      refine Fin.cases ?_ (fun j => ?_) μ <;> simp
    rw [e]
    exact spaceEmbedding.hasFDerivAt.add_const _
  have hc := (hf (Fin.cons t y)).hasFDerivAt.comp y h
  change fderiv ℝ (f ∘ fun z => Fin.cons t z) y (Pi.single i 1) = _
  rw [hc.fderiv, ContinuousLinearMap.comp_apply, spaceEmbedding_single, partialDeriv]

/-- **Integration by parts** in the slice:
`∫ ∂_i f(t, y) w(y) dy = -∫ f(t, y) ∂_i w(y) dy`. -/
theorem sliceIntegral_partialDeriv_succ (hf : ContDiff ℝ 1 f) (hs : SpatiallySupported f R)
    (hw : ContDiff ℝ 1 w) (i : Fin 3) (t : ℝ) :
    sliceIntegral (partialDeriv i.succ f) w t = -sliceIntegral f (partialDeriv i w) t := by
  have hg : ContDiff ℝ 1 fun z : Fin 3 → ℝ => f (Fin.cons t z) := by
    refine hf.comp (contDiff_pi.2 fun μ => ?_)
    refine Fin.cases ?_ (fun j => ?_) μ
    · simpa using contDiff_const
    · simpa using contDiff_pi.1 contDiff_id j
  have hgs : HasCompactSupport fun z : Fin 3 → ℝ => f (Fin.cons t z) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Fin 3 → ℝ) R) fun y hy => by
      rw [mem_closedBall_zero_iff, not_le] at hy
      exact hs.apply_cons_eq_zero t hy
  have h := integral_mul_partialDeriv hw hg hgs i
  simp only [partialDeriv_slice (hf.differentiable one_ne_zero)] at h
  simp only [sliceIntegral, mul_comm (partialDeriv i.succ f _), h, mul_comm (partialDeriv i w _)]

end PhysicsMath.Mathematics
