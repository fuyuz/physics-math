module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Liouville

/-!
# Real analyticity of an integral with a parameter

If `F z q` is holomorphic in `z` near the real point `x₀` and jointly continuous, then
`x ↦ ∫ re F(x, q) dq` is real analytic at `x₀`. Pure mathematics; no physical assumption is used.

## Main results
- `analyticAt_re_intervalIntegral`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Set Metric MeasureTheory Filter Function
open scoped Topology NNReal

theorem analyticAt_re_intervalIntegral {F : ℂ → ℝ → ℂ} {a b x₀ r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn (uncurry F) (closedBall (x₀ : ℂ) r ×ˢ uIcc a b))
    (hd : ∀ q ∈ uIcc a b, DifferentiableOn ℂ (fun z => F z q) (closedBall (x₀ : ℂ) r)) :
    AnalyticAt ℝ (fun x : ℝ => ∫ q in a..b, (F x q).re) x₀ := by
  obtain ⟨M, hM⟩ :=
    ((isCompact_closedBall (x₀ : ℂ) r).prod isCompact_uIcc).exists_bound_of_continuousOn
    hc
  have hcq : ∀ z ∈ closedBall (x₀ : ℂ) r, ContinuousOn (F z) (uIcc a b) := fun z hz =>
    hc.comp (continuousOn_const.prodMk continuousOn_id) fun q hq => ⟨hz, hq⟩
  have hsub : ∀ z ∈ ball (x₀ : ℂ) (r / 2), ∀ w ∈ ball z (r / 4),
      closedBall w (r / 8) ⊆ ball (x₀ : ℂ) r := by
    intro z hz w hw v hv
    rw [mem_ball] at hz hw ⊢
    rw [mem_closedBall] at hv
    have := dist_triangle4 v w z (x₀ : ℂ)
    linarith
  have hmeas : ∀ z ∈ closedBall (x₀ : ℂ) r,
      AEStronglyMeasurable (F z) (volume.restrict (uIoc a b)) := fun z hz =>
    ((hcq z hz).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  have hΦ : DifferentiableOn ℂ (fun z => ∫ q in a..b, F z q) (ball (x₀ : ℂ) (r / 2)) := by
    intro z hz
    have hzr : z ∈ ball (x₀ : ℂ) r := ball_subset_ball (by linarith) hz
    have hs : ball z (r / 4) ⊆ ball (x₀ : ℂ) r := fun w hw =>
      hsub z hz w hw (mem_closedBall_self (by linarith))
    have hderiv : ∀ q ∈ uIcc a b, ∀ w ∈ ball z (r / 4),
        ‖deriv (fun v => F v q) w‖ ≤ M / (r / 8) := by
      intro q hq w hw
      have h1 := hsub z hz w hw
      refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith) ?_ fun v hv => ?_
      · refine ⟨(hd q hq).mono ((ball_subset_closedBall.trans h1).trans ball_subset_closedBall),
          ?_⟩
        refine (hd q hq).continuousOn.mono ?_
        exact (closure_ball_subset_closedBall.trans h1).trans ball_subset_closedBall
      · exact hM (v, q) ⟨ball_subset_closedBall (h1 (sphere_subset_closedBall hv)), hq⟩
    have hM0 : 0 ≤ M / (r / 8) := by
      refine div_nonneg ?_ (by linarith)
      exact le_trans (norm_nonneg _) (hM (z, a) ⟨ball_subset_closedBall hzr, left_mem_uIcc⟩)
    have hdiffAt : ∀ q ∈ uIcc a b, ∀ w ∈ ball (x₀ : ℂ) r, DifferentiableAt ℂ (fun v => F v q) w :=
      fun q hq w hw => (hd q hq).differentiableAt
        (mem_of_superset (isOpen_ball.mem_nhds hw) ball_subset_closedBall)
    have hderivMeas : AEStronglyMeasurable (fun q => deriv (fun v => F v q) z)
        (volume.restrict (uIoc a b)) := by
      set u : ℕ → ℂ := fun n => (r / 4 / (n + 2) : ℝ) with hu
      have hu0 : Tendsto u atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
        · have : Tendsto (fun n : ℕ => r / 4 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have h2 := (Complex.continuous_ofReal.tendsto 0).comp this
          rwa [Complex.ofReal_zero] at h2
        · exact Complex.ofReal_ne_zero.mpr (div_pos (by linarith) (by positivity)).ne'
      have huz : ∀ n, z + u n ∈ closedBall (x₀ : ℂ) r := by
        intro n
        refine ball_subset_closedBall (hs ?_)
        rw [mem_ball, dist_self_add_left, hu, Complex.norm_real, Real.norm_of_nonneg
          (div_nonneg (by linarith) (by positivity))]
        exact div_lt_self (by linarith) (by
          have := Nat.cast_nonneg (α := ℝ) n
          linarith)
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun n q => (u n)⁻¹ • (F (z + u n) q - F z q))
        (fun n => ((hmeas _ (huz n)).sub
          (hmeas _ (ball_subset_closedBall hzr))).fun_const_smul _) ?_
      refine (ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun q hq => ?_)
      exact (hdiffAt q (uIoc_subset_uIcc hq) z hzr).hasDerivAt.tendsto_slope_zero.comp hu0
    have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip
      (μ := volume) (F := F) (x₀ := z) (a := a) (b := b) (s := ball z (r / 4))
      (bound := fun _ => M / (r / 8)) (F' := fun q => deriv (fun v => F v q) z)
      (ball_mem_nhds z (by linarith))
      (by
        filter_upwards [isOpen_ball.mem_nhds hzr] with w hw
        exact hmeas w (ball_subset_closedBall hw))
      (hcq z (ball_subset_closedBall hzr)).intervalIntegrable hderivMeas
      (Eventually.of_forall fun q hq => by
        rw [Real.nnabs_of_nonneg hM0]
        refine (convex_ball z (r / 4)).lipschitzOnWith_of_nnNorm_deriv_le
          (fun w hw => hdiffAt q (uIoc_subset_uIcc hq) w (hs hw)) fun w hw => ?_
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hM0]
        exact hderiv q (uIoc_subset_uIcc hq) w hw)
      intervalIntegrable_const
      (Eventually.of_forall fun q hq => (hdiffAt q (uIoc_subset_uIcc hq) z hzr).hasDerivAt)
    exact h.2.differentiableAt.differentiableWithinAt
  have h1 : AnalyticAt ℂ (fun z => ∫ q in a..b, F z q) (x₀ : ℂ) :=
    hΦ.analyticAt (ball_mem_nhds _ (by linarith))
  have h2 : AnalyticAt ℝ (fun x : ℝ => (∫ q in a..b, F x q).re) x₀ :=
    (Complex.reCLM.analyticAt _).comp
      ((h1.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt x₀))
  refine h2.congr ?_
  filter_upwards [ball_mem_nhds x₀ hr] with x hx
  have hx' : (x : ℂ) ∈ closedBall (x₀ : ℂ) r := by
    rw [mem_closedBall, Complex.isometry_ofReal.dist_eq]
    exact (mem_ball.mp hx).le
  exact (Complex.reCLM.intervalIntegral_comp_comm (hcq _ hx').intervalIntegrable).symm

/-- A composition `g (U x q)` with `g` holomorphic near the values at `x₀`. -/
theorem analyticAt_re_intervalIntegral_comp {U : ℂ → ℝ → ℂ} {g : ℂ → ℂ} {s : Set ℂ}
    {a b x₀ : ℝ} (hU : Continuous (uncurry U)) (hUd : ∀ q, Differentiable ℂ fun z => U z q)
    (hs : IsOpen s) (hg : DifferentiableOn ℂ g s) (h : ∀ q ∈ uIcc a b, U x₀ q ∈ s) :
    AnalyticAt ℝ (fun x : ℝ => ∫ q in a..b, (g (U x q)).re) x₀ := by
  have hK : IsCompact (({(x₀ : ℂ)} : Set ℂ) ×ˢ uIcc a b) :=
    isCompact_singleton.prod isCompact_uIcc
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open (hs.preimage hU) (by
    rintro ⟨z, q⟩ ⟨rfl, hq⟩
    exact h q hq)
  have hmem : ∀ z ∈ closedBall (x₀ : ℂ) δ, ∀ q ∈ uIcc a b, U z q ∈ s := by
    intro z hz q hq
    refine hsub (mem_cthickening_of_dist_le (z, q) ((x₀ : ℂ), q) δ _ ⟨rfl, hq⟩ ?_)
    rw [Prod.dist_eq, dist_self]
    exact max_le (mem_closedBall.mp hz) hδ.le
  refine analyticAt_re_intervalIntegral (F := fun z q => g (U z q)) hδ ?_ fun q hq => ?_
  · exact hg.continuousOn.comp hU.continuousOn fun p hp => hmem p.1 hp.1 p.2 hp.2
  · exact hg.comp (hUd q).differentiableOn fun z hz => hmem z hz q hq

end PhysicsMath.Mathematics
