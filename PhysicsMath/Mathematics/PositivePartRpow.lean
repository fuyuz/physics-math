module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Powers of the positive part

`s ↦ (max s 0)^p` is differentiable everywhere for `p > 1`. Pure analysis; no physical assumption
is used.

## Main results
- `hasDerivAt_max_zero_rpow`
-/

@[expose] public section

open Filter
open scoped Topology

namespace PhysicsMath.Mathematics

/-- `d/ds (max s 0)^p = p (max s 0)^(p-1)` for `p > 1`, also at `s = 0`. -/
theorem hasDerivAt_max_zero_rpow {p : ℝ} (hp : 1 < p) (s : ℝ) :
    HasDerivAt (fun s => max s 0 ^ p) (p * max s 0 ^ (p - 1)) s := by
  have p0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have p1 : p - 1 ≠ 0 := (sub_pos.2 hp).ne'
  rcases lt_trichotomy s 0 with h | h | h
  · rw [max_eq_right h.le, Real.zero_rpow p1, mul_zero]
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with r hr
    rw [max_eq_right (le_of_lt hr), Real.zero_rpow p0]
  · subst h
    rw [max_self, Real.zero_rpow p1, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have lim : Tendsto (fun t : ℝ => |t| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have c : Continuous fun t : ℝ => |t| ^ (p - 1) :=
        continuous_abs.rpow_const fun _ => Or.inr (sub_pos.2 hp).le
      simpa [Real.zero_rpow p1] using (c.tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ lim
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    have t0 : 0 < |t| := abs_pos.2 ht
    rw [zero_add, max_self, Real.zero_rpow p0, sub_zero, norm_smul, norm_inv, Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
    have le : max t 0 ^ p ≤ |t| ^ p :=
      Real.rpow_le_rpow (le_max_right _ _) (max_le (le_abs_self t) (abs_nonneg t))
        (zero_lt_one.trans hp).le
    rw [inv_mul_le_iff₀ t0]
    refine le.trans_eq ?_
    rw [Real.rpow_sub_one t0.ne']
    field_simp
  · rw [max_eq_left h.le]
    refine (Real.hasDerivAt_rpow_const (Or.inl h.ne')).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with r hr
    rw [max_eq_left (le_of_lt hr)]

end PhysicsMath.Mathematics
