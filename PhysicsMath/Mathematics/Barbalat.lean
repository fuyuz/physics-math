module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.OrderClosed

/-!
# Barbalat's lemma for a Lipschitz derivative

If `f` converges for `t → ∞` and its derivative is Lipschitz continuous on a half line, then the
derivative tends to zero. Pure analysis; no physical assumption is used.

## Main results
- `tendsto_zero_of_tendsto_of_lipschitzOnWith`
-/

@[expose] public section

open Set Filter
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

end PhysicsMath.Mathematics
