module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Group.Continuity

/-!
# The spherical Bessel function `j₁` at the origin

`(sin x - x cos x)/x³ → 1/3` for `x → 0`. Pure analysis; no physical assumption is used.

## Main results
- `tendsto_sin_sub_mul_cos_div_cube`
-/

@[expose] public section

open Filter
open scoped Topology

namespace PhysicsMath.Mathematics

theorem tendsto_sin_sub_mul_cos_div_cube :
    Tendsto (fun x : ℝ => (Real.sin x - x * Real.cos x) / x ^ 3) (𝓝[≠] 0) (𝓝 (1 / 3)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (g := fun x : ℝ => x ^ 2)
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_)
  · have h1 : ∀ᶠ x : ℝ in 𝓝[≠] 0, |x| ≤ 1 := by
      refine nhdsWithin_le_nhds ?_
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with x hx
      simpa using hx
    filter_upwards [h1, self_mem_nhdsWithin] with x hx (hx0 : x ≠ 0)
    have h3 : 0 < |x| ^ 3 := pow_pos (abs_pos.2 hx0) 3
    have e : (Real.sin x - x * Real.cos x) / x ^ 3 - 1 / 3
        = ((Real.sin x - (x - x ^ 3 / 6)) - x * (Real.cos x - (1 - x ^ 2 / 2))) / x ^ 3 := by
      field_simp
      ring
    have e5 : x ^ 2 * |x| ^ 3 = |x| ^ 5 := by rw [← sq_abs, ← pow_add]
    rw [e, Real.norm_eq_abs, abs_div, abs_pow, div_le_iff₀ h3, e5]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have hc := mul_le_mul_of_nonneg_left (Real.cos_bound hx) (abs_nonneg x)
    have hs := Real.sin_bound hx
    have h5 : |x| * (|x| ^ 4 * (5 / 96)) = |x| ^ 5 * (5 / 96) := by ring
    have h0 : 0 ≤ |x| ^ 5 := pow_nonneg (abs_nonneg x) 5
    linarith
  · have h : Tendsto (fun x : ℝ => x ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
    rw [zero_pow two_ne_zero] at h
    exact h.mono_left nhdsWithin_le_nhds

end PhysicsMath.Mathematics
