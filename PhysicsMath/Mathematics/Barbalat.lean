module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.OrderClosed

/-!
# Barbalat's lemma for a Lipschitz derivative

If `f` converges for `t → ∞` and its derivative is Lipschitz continuous on a half line, then the
derivative tends to zero. Pure analysis; no physical assumption is used.

## Main results
- `tendsto_zero_of_tendsto_of_lipschitzOnWith`
- `tendsto_of_mul_sq_sub_div_le`: from the dissipation to the limit of the variable
-/

@[expose] public section

open Set Filter Real
open scoped Topology NNReal

namespace PhysicsMath.Mathematics

/-- **Barbalat's lemma**: if `f` converges at infinity and `f' = g` is Lipschitz on `[a, ∞)`, then
`g → 0`. -/
theorem tendsto_zero_of_tendsto_of_lipschitzOnWith {f g : ℝ → ℝ} {a L : ℝ} {K : ℝ≥0}
    (hf : Tendsto f atTop (𝓝 L)) (hd : ∀ t, a ≤ t → HasDerivWithinAt f (g t) (Ici a) t)
    (hg : LipschitzOnWith K g (Ici a)) : Tendsto g atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hK : (0 : ℝ) < K + 1 := by positivity
  set δ := ε / (2 * (K + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hdiff : Tendsto (fun t => f (t + δ) - f t) atTop (𝓝 0) := by
    have := (hf.comp (tendsto_atTop_add_const_right atTop δ tendsto_id)).sub hf
    rwa [sub_self] at this
  filter_upwards [Metric.tendsto_nhds.1 hdiff (δ * (ε / 2)) (by positivity),
    eventually_ge_atTop a] with t ht hta
  rw [dist_zero_right, Real.norm_eq_abs] at ht
  rw [dist_zero_right, Real.norm_eq_abs]
  have hsub : Icc t (t + δ) ⊆ Ici a := fun s hs => hta.trans hs.1
  obtain ⟨s, hs, hsl⟩ := exists_hasDerivAt_eq_slope f g (lt_add_of_pos_right t hδ0)
    (fun s hs => ((hd s (hsub hs)).continuousWithinAt).mono hsub)
    (fun s hs => (hd s (hta.trans hs.1.le)).hasDerivAt (Ici_mem_nhds (hta.trans_lt hs.1)))
  rw [add_sub_cancel_left] at hsl
  have h1 : |g s| < ε / 2 := by
    rw [hsl, abs_div, abs_of_pos hδ0, div_lt_iff₀ hδ0, mul_comm]
    exact ht
  have h2 : |g t - g s| ≤ K * δ := by
    have h3 := hg.dist_le_mul t hta s (hta.trans hs.1.le)
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm t s,
      abs_of_nonneg (sub_nonneg.2 hs.1.le)] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left (by linarith [hs.2]) K.coe_nonneg)
  have h4 : (K : ℝ) * δ < ε / 2 := by
    have : (K + 1 : ℝ) * δ = ε / 2 := by
      rw [hδ]
      field_simp
    linarith
  calc |g t| = |(g t - g s) + g s| := by rw [sub_add_cancel]
    _ ≤ |g t - g s| + |g s| := abs_add_le _ _
    _ < ε := by linarith

/-- If `g → 0` and `-g` dominates `(N - N̄)²/N` while `N` stays positive and bounded, then
`N → N̄`. -/
theorem tendsto_of_mul_sq_sub_div_le {N g : ℝ → ℝ} {Nb M k : ℝ} (hk : 0 < k)
    (hg : Tendsto g atTop (𝓝 0))
    (h : ∀ᶠ t in atTop, 0 < N t ∧ N t ≤ M ∧ k * ((N t - Nb) ^ 2 / N t) ≤ -g t) :
    Tendsto N atTop (𝓝 Nb) := by
  have hsqlim : Tendsto (fun t => (N t - Nb) ^ 2) atTop (𝓝 0) := by
    have hbig : Tendsto (fun t => M / k * -g t) atTop (𝓝 0) := by
      simpa using hg.neg.const_mul (M / k)
    refine squeeze_zero' (Eventually.of_forall fun t => sq_nonneg _) ?_ hbig
    filter_upwards [h] with t ⟨hN, hNM, hdrop⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ hk]
    calc (N t - Nb) ^ 2 * k
        = N t * (k * ((N t - Nb) ^ 2 / N t)) := by
          field_simp
      _ ≤ M * -g t := mul_le_mul hNM hdrop
          (mul_nonneg hk.le (div_nonneg (sq_nonneg _) hN.le)) (hN.le.trans hNM)
  have habs : Tendsto (fun t => |N t - Nb|) atTop (𝓝 0) := by
    have := hsqlim.sqrt
    simpa only [sqrt_sq_eq_abs, sqrt_zero] using this
  exact tendsto_sub_nhds_zero_iff.1 ((tendsto_zero_iff_abs_tendsto_zero _).2 habs)

end PhysicsMath.Mathematics
