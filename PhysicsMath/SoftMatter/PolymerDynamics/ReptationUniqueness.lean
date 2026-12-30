module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import PhysicsMath.SoftMatter.PolymerDynamics.Reptation

/-!
# Reptation: the solution is unique

The boundary value problem of the tube (`Reptation.lean`) has only one solution, the series, so
the surviving part of the tube is `ψ(t) = (8/π²) ∑_{p odd} p^{-2} e^{-p² t/τ_d}`. The proof is
the energy estimate: `∫ (u - v)² ds` cannot increase, and it vanishes at the start.

## Physical assumptions
Those of `Reptation.lean`.

## Main results
- `IsTubeSolution.eq_tubeSeries`: **uniqueness**
- `IsTubeSolution.average_eq`: the surviving part of the tube

## References
- M. Doi, S. F. Edwards, *Dynamics of concentrated polymer systems. Part 1. Brownian motion in
  the equilibrium state*, J. Chem. Soc., Faraday Trans. 2 **74**, 1789 (1978)
-/

@[expose] public section

open MeasureTheory Set Real Filter PhysicsMath.Mathematics intervalIntegral
open scoped Topology

namespace PhysicsMath.SoftMatter.PolymerDynamics

variable {D L s t : ℝ} {u us ut : ℝ → ℝ → ℝ}

/-! ### Uniqueness -/

private theorem IsTubeSolution.continuousOn_slice {v : ℝ → ℝ → ℝ}
    (h : ContinuousOn (Function.uncurry v) (Icc 0 L ×ˢ Ioi 0)) (ht : 0 < t) :
    ContinuousOn (fun s => v s t) (Icc 0 L) :=
  h.comp (continuousOn_id.prodMk continuousOn_const) fun _ hs => ⟨hs, ht⟩

/-- **The solution is unique**: `∫ (u - v)² ds` cannot increase, and it vanishes at the start. -/
theorem IsTubeSolution.eq_tubeSeries (h : IsTubeSolution D L u us ut) (hD : 0 < D) (hL : 0 < L)
    (ht : 0 < t) (hs : s ∈ Icc 0 L) : u s t = tubeSeries D L s t := by
  obtain ⟨vs, vt, h'⟩ := isTubeSolution_tubeSeries hD hL
  set v := tubeSeries D L
  set w : ℝ → ℝ → ℝ := fun s t => u s t - v s t with hw
  set wt : ℝ → ℝ → ℝ := fun s t => ut s t - vt s t with hwt
  have hwc : ContinuousOn (Function.uncurry w) (Icc 0 L ×ˢ Ioi 0) :=
    h.continuousOn.sub h'.continuousOn
  have hwtc : ContinuousOn (Function.uncurry wt) (Icc 0 L ×ˢ Ioi 0) :=
    h.continuousOn_time.sub h'.continuousOn_time
  set E : ℝ → ℝ := fun t => ∫ s in 0..L, w s t ^ 2 with hE
  have hsq : ∀ t, 0 < t → IntervalIntegrable (fun s => w s t ^ 2) volume 0 L := fun t ht =>
    ((IsTubeSolution.continuousOn_slice hwc ht).pow 2).intervalIntegrable_of_Icc hL.le
  have huIoc : uIoc 0 L ⊆ Icc 0 L := by
    rw [uIoc_of_le hL.le]
    exact Ioc_subset_Icc_self
  -- the derivative of the energy
  have hEd : ∀ t0, 0 < t0 → HasDerivAt E (∫ s in 0..L, 2 * w s t0 * wt s t0) t0 := by
    intro t0 ht0
    have hsub : Icc 0 L ×ˢ Icc (t0 / 2) (t0 + 1) ⊆ Icc 0 L ×ˢ Ioi (0 : ℝ) :=
      prod_mono Subset.rfl fun y hy => (half_pos ht0).trans_le hy.1
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (((continuousOn_const.mul (hwc.mono hsub)).mul (hwtc.mono hsub)) :
        ContinuousOn (fun z : ℝ × ℝ => 2 * w z.1 z.2 * wt z.1 z.2)
          (Icc 0 L ×ˢ Icc (t0 / 2) (t0 + 1)))
    have hnhds : Ioo (t0 / 2) (t0 + 1) ∈ 𝓝 t0 :=
      Ioo_mem_nhds (half_lt_self ht0) (lt_add_one t0)
    have hmeas : ∀ y, 0 < y → AEStronglyMeasurable (fun s => w s y ^ 2)
        (volume.restrict (uIoc 0 L)) := fun y hy =>
      (((IsTubeSolution.continuousOn_slice hwc hy).pow 2).mono huIoc).aestronglyMeasurable
        measurableSet_uIoc
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun y s => w s y ^ 2) (F' := fun y s => 2 * w s y * wt s y) (bound := fun _ => B)
      hnhds ?_ (hsq t0 ht0) ?_ ?_ intervalIntegrable_const ?_).2
    · filter_upwards [isOpen_Ioi.mem_nhds ht0] with y hy using hmeas y hy
    · exact ((((continuousOn_const.mul (IsTubeSolution.continuousOn_slice hwc ht0)).mul
        (IsTubeSolution.continuousOn_slice hwtc ht0)).mono huIoc).aestronglyMeasurable
        measurableSet_uIoc)
    · exact ae_of_all _ fun s hs y hy => hB (s, y) ⟨huIoc hs, Ioo_subset_Icc_self hy⟩
    · refine ae_of_all _ fun s hs y hy => ?_
      have hy0 : 0 < y := (half_pos ht0).trans hy.1
      refine (((h.hasDerivAt_time s (huIoc hs) y hy0).sub
        (h'.hasDerivAt_time s (huIoc hs) y hy0)).fun_pow 2).congr_deriv ?_
      simp only [hw, hwt, Pi.sub_apply]
      push_cast
      ring
  -- the energy cannot increase
  have hneg : ∀ t0, 0 < t0 → ∫ s in 0..L, 2 * w s t0 * wt s t0 ≤ 0 := by
    intro t0 ht0
    set ws : ℝ → ℝ := fun s => us s t0 - vs s t0 with hws
    have hIcc : uIcc 0 L = Icc 0 L := uIcc_of_le hL.le
    have hd1 : ∀ s ∈ uIcc 0 L, HasDerivAt (fun s => w s t0) (ws s) s := fun s hs => by
      rw [hIcc] at hs
      exact (h.hasDerivAt_space t0 ht0 s hs).sub (h'.hasDerivAt_space t0 ht0 s hs)
    have hd2 : ∀ s ∈ uIcc 0 L, HasDerivAt ws (wt s t0 / D) s := fun s hs => by
      rw [hIcc] at hs
      refine ((h.equation t0 ht0 s hs).sub (h'.equation t0 ht0 s hs)).congr_deriv ?_
      simp only [hwt]
      ring
    have hwsc : ContinuousOn ws (uIcc 0 L) := fun s hs =>
      (hd2 s hs).continuousAt.continuousWithinAt
    have hwtD : IntervalIntegrable (fun s => wt s t0 / D) volume 0 L :=
      ((IsTubeSolution.continuousOn_slice hwtc ht0).div_const D).intervalIntegrable_of_Icc hL.le
    have hparts := integral_mul_deriv_eq_deriv_mul hd1 hd2 hwsc.intervalIntegrable hwtD
    have h0 : w 0 t0 = 0 := by rw [hw]; simp only [h.left t0 ht0, h'.left t0 ht0, sub_self]
    have hL0 : w L t0 = 0 := by rw [hw]; simp only [h.right t0 ht0, h'.right t0 ht0, sub_self]
    rw [h0, hL0, zero_mul, zero_mul, sub_zero, zero_sub] at hparts
    have h1 : ∫ s in 0..L, 2 * w s t0 * wt s t0
        = 2 * D * ∫ s in 0..L, w s t0 * (wt s t0 / D) := by
      rw [← intervalIntegral.integral_const_mul]
      refine integral_congr fun s _ => ?_
      have := hD.ne'
      field_simp
    have h2 : 0 ≤ ∫ s in 0..L, ws s * ws s :=
      intervalIntegral.integral_nonneg hL.le fun s _ => mul_self_nonneg _
    rw [h1, hparts]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (neg_nonpos.2 h2)
  have hanti : AntitoneOn E (Ioi 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => ∫ s in 0..L, 2 * w s t * wt s t)
      (convex_Ioi 0) (fun y hy => (hEd y hy).continuousAt.continuousWithinAt) (fun y hy => ?_)
      fun y hy => ?_
    · rw [interior_Ioi] at hy
      exact (hEd y hy).hasDerivWithinAt
    · rw [interior_Ioi] at hy
      exact hneg y hy
  -- it vanishes at the start
  have hE0 : Tendsto E (𝓝[>] 0) (𝓝 0) := by
    have hlim := (h.initial.const_mul 2).add (h'.initial.const_mul 2)
    rw [mul_zero, add_zero] at hlim
    refine squeeze_zero' (eventually_nhdsWithin_of_forall fun y _ =>
      intervalIntegral.integral_nonneg hL.le fun s _ => sq_nonneg _)
      (eventually_nhdsWithin_of_forall fun y (hy : 0 < y) => ?_) hlim
    have i1 : IntervalIntegrable (fun s => (u s y - 1) ^ 2) volume 0 L :=
      (((IsTubeSolution.continuousOn_slice h.continuousOn hy).sub
        continuousOn_const).pow 2).intervalIntegrable_of_Icc hL.le
    have i2 : IntervalIntegrable (fun s => (v s y - 1) ^ 2) volume 0 L :=
      (((IsTubeSolution.continuousOn_slice h'.continuousOn hy).sub
        continuousOn_const).pow 2).intervalIntegrable_of_Icc hL.le
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (i1.const_mul 2) (i2.const_mul 2)]
    refine integral_mono_on hL.le (hsq y hy) ((i1.const_mul 2).add (i2.const_mul 2))
      fun s _ => ?_
    simp only [hw]
    nlinarith [sq_nonneg (u s y - 1 + (v s y - 1))]
  have hEt : E t = 0 := by
    refine le_antisymm (ge_of_tendsto hE0 ?_)
      (intervalIntegral.integral_nonneg hL.le fun s _ => sq_nonneg _)
    filter_upwards [Ioo_mem_nhdsGT ht] with y hy
    exact hanti hy.1 ht hy.2.le
  by_contra hne
  have hpos : 0 < E t :=
    integral_pos hL ((IsTubeSolution.continuousOn_slice hwc ht).pow 2)
      (fun _ _ => sq_nonneg _) ⟨s, hs, sq_pos_of_ne_zero (sub_ne_zero.2 hne)⟩
  exact hpos.ne' hEt

/-- **The surviving part of the tube** is `ψ(t) = (1/L) ∫₀^L ψ(s, t) ds
= (8/π²) ∑_{p odd} p^{-2} e^{-p² t/τ_d}`. -/
theorem IsTubeSolution.average_eq (h : IsTubeSolution D L u us ut) (hD : 0 < D) (hL : 0 < L)
    (ht : 0 < t) :
    (∫ s in 0..L, u s t) / L = tubeSurvival (disengagementTime D L) t := by
  have h1 : ∫ s in 0..L, u s t = ∫ s in 0..L, tubeSeries D L s t :=
    integral_congr fun s hs => h.eq_tubeSeries hD hL ht (by rwa [uIcc_of_le hL.le] at hs)
  rw [h1, integral_tubeSeries hD hL ht, mul_div_cancel_left₀ _ hL.ne']

end PhysicsMath.SoftMatter.PolymerDynamics
