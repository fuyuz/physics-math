module

public import Mathlib.Analysis.Calculus.MeanValue

/-!
# The growth of a function whose derivative has a limit

If `f' → L` at infinity, then `f(t)/t → L`. Pure analysis; no physical assumption is used.

## Main results
- `tendsto_div_atTop_of_tendsto_deriv`
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace PhysicsMath.Mathematics

/-- If the derivative of `f` tends to `L`, then `f t / t` tends to `L`. -/
theorem tendsto_div_atTop_of_tendsto_deriv {f f' : ℝ → ℝ} {L : ℝ}
    (hf : ∀ᶠ t in atTop, HasDerivAt f (f' t) t) (hL : Tendsto f' atTop (𝓝 L)) :
    Tendsto (fun t => f t / t) atTop (𝓝 L) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  have h1 := Metric.tendsto_nhds.1 hL (ε / 2) (half_pos hε)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hf.and h1)
  set T := max T₀ 0 with hTdef
  have T0 : 0 ≤ T := le_max_right _ _
  have hT : ∀ s, T ≤ s → HasDerivAt f (f' s) s ∧ dist (f' s) L < ε / 2 := fun s hs =>
    hT₀ s ((le_max_left _ _).trans hs)
  set C := |f T - L * T| with hC
  refine ⟨max (max T 1) (2 * C / ε + 1), fun t ht => ?_⟩
  have htT : T ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have ht0 : 0 < t := one_pos.trans_le ((le_max_right _ _).trans ((le_max_left _ _).trans ht))
  have htC : 2 * C / ε + 1 ≤ t := (le_max_right _ _).trans ht
  have key : ‖(f t - L * t) - (f T - L * T)‖ ≤ ε / 2 * ‖t - T‖ := by
    refine (convex_Ici T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => f s - L * s) (f' := fun s => f' s - L) (fun s hs => ?_) (fun s hs => ?_)
      self_mem_Ici htT
    · exact (((hT s hs).1.sub ((hasDerivAt_id' s).const_mul L)).congr_deriv
        (by rw [mul_one])).hasDerivWithinAt
    · rw [← dist_eq_norm]
      exact (hT s hs).2.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 htT)] at key
  have h2 : |f t - L * t| ≤ C + ε / 2 * (t - T) := by
    have := abs_sub_abs_le_abs_sub (f t - L * t) (f T - L * T)
    linarith
  -- the error grows at most like `ε t / 2`
  have hCt : 2 * C < t * ε := (div_lt_iff₀ hε).1 (by linarith)
  have h3 : |f t - L * t| < ε * t := by
    linarith [mul_nonneg (half_pos hε).le T0]
  rw [Real.dist_eq, div_sub' ht0.ne', abs_div, abs_of_pos ht0, div_lt_iff₀ ht0, mul_comm t]
  exact h3

end PhysicsMath.Mathematics
