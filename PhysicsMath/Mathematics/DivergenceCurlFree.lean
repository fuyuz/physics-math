module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import PhysicsMath.Mathematics.IntegrationByParts
public import PhysicsMath.Mathematics.MaximumPrinciple
public import PhysicsMath.Mathematics.NewtonPotential

/-!
# Fields without divergence and curl

A `C¹` vector field on `ℝ^d` whose Jacobian is symmetric (it has no curl) and has trace zero (it
has no divergence), and that tends to zero at infinity, vanishes. The field is smoothed with a
bump function; the smoothed field is harmonic, and the maximum principle applies. Pure analysis;
no physical assumption is used.

## Main results
- `eq_zero_of_divergence_curl_free`
-/

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Convolution

namespace PhysicsMath.Mathematics

variable {d : ℕ} [NeZero d]

/-- **A field without divergence and curl that vanishes at infinity is zero.** -/
theorem eq_zero_of_divergence_curl_free {D : (Fin d → ℝ) → Fin d → ℝ}
    (hD : ∀ k, ContDiff ℝ 1 fun y => D y k)
    (hdiv : ∀ y, ∑ i, partialDeriv i (fun z => D z i) y = 0)
    (hcurl : ∀ y i k, partialDeriv i (fun z => D z k) y = partialDeriv k (fun z => D z i) y)
    (hlim : ∀ k, Tendsto (fun y => D y k) (cocompact (Fin d → ℝ)) (𝓝 0)) : D = 0 := by
  funext x₀ k₀
  set φ : ℕ → ContDiffBump (0 : Fin d → ℝ) := fun n =>
    ⟨((n : ℝ) + 1)⁻¹ / 2, ((n : ℝ) + 1)⁻¹, by positivity, half_lt_self (by positivity)⟩ with hφ
  -- the smoothed fields vanish
  have key : ∀ n x k,
      ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y => D y k) x = 0 := by
    intro n x k
    set ψ : (Fin d → ℝ) → ℝ := (φ n).normed volume with hψ
    have hψd : ContDiff ℝ ∞ ψ := (φ n).contDiff_normed
    have hψs : HasCompactSupport ψ := (φ n).hasCompactSupport_normed
    set E : Fin d → (Fin d → ℝ) → ℝ := fun k =>
      ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y => D y k with hE
    have hEd : ∀ k, ContDiff ℝ ∞ (E k) := fun k =>
      hψs.contDiff_convolution_left _ hψd (hD k).continuous.locallyIntegrable
    have hEi : ∀ k x, E k x = ∫ y, D y k * ψ (x - y) := by
      intro k x
      rw [hE]
      simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      rw [← integral_sub_left_eq_self (fun y => D y k * ψ (x - y)) volume x]
      simp only [sub_sub_cancel, mul_comm]
    -- the derivative may be taken of the field
    have hdE : ∀ k i, partialDeriv i (E k)
        = ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] partialDeriv i fun y => D y k := by
      intro k i
      funext x
      have h := hψs.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
        (hψd.of_le (by exact_mod_cast le_top)) (hD k).continuous.locallyIntegrable x
      have h1 : partialDeriv i (E k) x = ∫ t, partialDeriv i ψ t * D (x - t) k := by
        have hex : ConvolutionExistsAt (fderiv ℝ ψ) (fun y => D y k) x
            ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (Fin d → ℝ)) volume :=
          (hψs.fderiv ℝ).convolutionExists_left _ (hψd.continuous_fderiv (by simp))
            (hD k).continuous.locallyIntegrable x
        rw [partialDeriv, hE, h.fderiv, convolution_def, ContinuousLinearMap.integral_apply hex]
        rfl
      set g : (Fin d → ℝ) → ℝ := fun y => ψ (x - y) with hg
      have hgd : ContDiff ℝ 1 g :=
        (hψd.of_le (by exact_mod_cast le_top)).comp (contDiff_const.sub contDiff_id)
      have hgs : HasCompactSupport g := hψs.comp_homeomorph (Homeomorph.subLeft x)
      have hp := integral_mul_partialDeriv (f := fun y => D y k) (hD k) hgd hgs i
      have hdg : ∀ y, partialDeriv i g y = -partialDeriv i ψ (x - y) := fun y => by
        have h : HasFDerivAt g ((fderiv ℝ ψ (x - y)).comp (-ContinuousLinearMap.id ℝ _)) y :=
          (hψd.differentiable (by simp) (x - y)).hasFDerivAt.comp y
            ((hasFDerivAt_id y).const_sub x)
        simp [partialDeriv, h.fderiv]
      simp only [hdg, mul_neg, integral_neg, neg_inj] at hp
      rw [h1, convolution_def]
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      rw [← integral_sub_left_eq_self (fun t => partialDeriv i ψ t * D (x - t) k) volume x,
        ← integral_sub_left_eq_self
          (fun t => ψ t * partialDeriv i (fun y => D y k) (x - t)) volume x]
      simp only [sub_sub_cancel]
      simp only [mul_comm (partialDeriv i ψ _), mul_comm (ψ _)]
      exact hp
    have hEh : IsHarmonicOn (E k) univ := by
      refine ⟨((hEd k).of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn, fun y _ => ?_⟩
      have hsym : ∀ i, partialDeriv i (E k) = partialDeriv k (E i) := fun i => by
        rw [hdE, hdE]
        congr 1
        exact funext fun z => hcurl z i k
      have h2 : ∀ i, ContDiff ℝ 2 (E i) := fun i =>
        (hEd i).of_le (WithTop.coe_le_coe.2 le_top)
      have hsum : (fun z => ∑ i, partialDeriv i (E i) z) = fun _ => 0 := by
        funext z
        have hint : ∀ i, Integrable fun t =>
            ψ t * partialDeriv i (fun y => D y i) (z - t) := fun i =>
          integrable_mul_of_hasCompactSupport
            (f := fun t => partialDeriv i (fun y => D y i) (z - t))
            ((continuous_partialDeriv (hD i)).comp (continuous_const.sub continuous_id))
            hψd.continuous hψs |>.congr (ae_of_all _ fun t => mul_comm _ _)
        simp only [hdE, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
        rw [← integral_finsetSum _ fun i _ => hint i]
        simp only [← Finset.mul_sum, hdiv, mul_zero, integral_zero]
      calc laplacian (E k) y = ∑ i, partialDeriv k (partialDeriv i (E i)) y := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hsym i, partialDeriv_comm (h2 i)]
        _ = partialDeriv k (fun z => ∑ i, partialDeriv i (E i) z) y :=
            (partialDeriv_sum fun i _ =>
              (contDiff_partialDeriv (n := 1) (h2 i)).differentiable one_ne_zero y).symm
        _ = 0 := by rw [hsum, partialDeriv_const]
    have hElim : Tendsto (E k) (cocompact (Fin d → ℝ)) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have h := (Metric.tendsto_nhds.1 (hlim k)) (ε / 2) (half_pos hε)
      rw [← Metric.cobounded_eq_cocompact] at h ⊢
      obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_norm.eventually_iff).1 h
      refine (hasBasis_cobounded_norm.eventually_iff).2 ⟨R + (φ n).rOut, trivial, fun x hx => ?_⟩
      refine lt_of_le_of_lt (dist_convolution_le (μ := volume) (x₀ := x) (z₀ := (0 : ℝ))
        (half_pos hε).le (φ n).support_normed_eq.subset (φ n).nonneg_normed (φ n).integral_normed
        (hD k).continuous.aestronglyMeasurable fun y hy => ?_) (half_lt_self hε)
      refine (hR ?_).le
      have h1 : ‖x‖ - ‖y‖ ≤ dist y x := by
        rw [dist_comm, dist_eq_norm]
        exact norm_sub_norm_le _ _
      have h2 := mem_ball.1 hy
      simp only [mem_ofPred_eq] at hx ⊢
      linarith
    have := hEh.eqOn_zero_of_tendsto isOpen_univ (hEd k).continuous.continuousOn (by simp)
      (hElim.mono_left inf_le_left) (mem_univ x)
    exact this
  have hr : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := by
    simpa only [hφ, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) (φ := φ) hr
    (hD k₀).continuous x₀
  simp only [key] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

end PhysicsMath.Mathematics
