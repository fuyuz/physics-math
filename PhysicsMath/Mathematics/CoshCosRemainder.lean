module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds

/-!
# The fourth-order terms of `cosh` and `cos`

The limits of the remainders after the quadratic term, divided by `x⁴`. Pure analysis; no physical
assumption is used.

## Main results
- `tendsto_cosh_sub_quadratic_div_pow`, `tendsto_cos_sub_quadratic_div_pow`
-/

@[expose] public section

open Real Filter
open scoped Topology

namespace PhysicsMath.Mathematics

/-- `(cosh x - 1 - x²/2) / x⁴ → 1/24`. -/
theorem tendsto_cosh_sub_quadratic_div_pow :
    Tendsto (fun x : ℝ => (cosh x - 1 - x ^ 2 / 2) / x ^ 4) (𝓝[≠] 0) (𝓝 (1 / 24)) := by
  have hb : ∀ x : ℝ, |x| ≤ 1 → |cosh x - (1 + x ^ 2 / 2 + x ^ 4 / 24)| ≤ |x| ^ 5 := by
    intro x hx
    have h1 := exp_bound (x := x) hx (n := 5) (by norm_num)
    have h2 := exp_bound (x := -x) (by rwa [abs_neg]) (n := 5) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial, abs_neg] at h1 h2
    have e : cosh x - (1 + x ^ 2 / 2 + x ^ 4 / 24)
        = ((exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24))
          + (exp (-x) - (1 + -x + x ^ 2 / 2 + (-x) ^ 3 / 6 + x ^ 4 / 24))) / 2 := by
      rw [cosh_eq]
      ring
    rw [e, abs_div, abs_two]
    have h3 := abs_add_le (exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24))
      (exp (-x) - (1 + -x + x ^ 2 / 2 + (-x) ^ 3 / 6 + x ^ 4 / 24))
    have h4 : 0 ≤ |x| ^ 5 := by positivity
    rw [show (-x) ^ 4 = x ^ 4 by ring] at h2
    linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun x : ℝ => |x|) (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((continuous_abs.tendsto' 0 0 abs_zero).mono_left nhdsWithin_le_nhds)
  have h1 : ∀ᶠ x : ℝ in 𝓝[≠] 0, |x| ≤ 1 := by
    refine mem_nhdsWithin_of_mem_nhds ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with x hx
    simpa using hx
  filter_upwards [h1, self_mem_nhdsWithin] with x hx (hx0 : x ≠ 0)
  have e : (cosh x - 1 - x ^ 2 / 2) / x ^ 4 - 1 / 24
      = (cosh x - (1 + x ^ 2 / 2 + x ^ 4 / 24)) / x ^ 4 := by
    field_simp
    ring
  have h4 : |x ^ 4| = |x| ^ 4 := abs_pow x 4
  rw [e, norm_div, Real.norm_eq_abs, Real.norm_eq_abs, h4,
    div_le_iff₀ (pow_pos (abs_pos.2 hx0) 4), ← pow_succ']
  exact hb x hx

/-- `(cos x - 1 + x²/2) / x⁴ → 1/24`. -/
theorem tendsto_cos_sub_quadratic_div_pow :
    Tendsto (fun x : ℝ => (cos x - 1 + x ^ 2 / 2) / x ^ 4) (𝓝[≠] 0) (𝓝 (1 / 24)) := by
  have h1 : Tendsto (fun x : ℝ => 1 / 24 - x ^ 2 / 720) (𝓝[≠] 0) (𝓝 (1 / 24)) :=
    ((by fun_prop : Continuous fun x : ℝ => 1 / 24 - x ^ 2 / 720).tendsto' 0 _
      (by norm_num)).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  all_goals
    filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
    have h4 : 0 < x ^ 4 := by positivity
  · rw [le_div_iff₀ h4]
    have h := sum_lt_cos hx (n := 4) (by decide) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linear_combination h.le
  · rw [div_le_iff₀ h4]
    have h := cos_le_sum x (n := 3) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linear_combination h

end PhysicsMath.Mathematics
