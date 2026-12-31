module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A sharper bound for the tail of the series of `artanh`

For `0 ≤ x < 1`,
`½ ln((1 + x)/(1 - x)) ≤ Σ_{i < n} x^{2i+1}/(2i+1) + x^{2n+1}/((2n+1)(1 - x²))`.
Mathlib has the bound without the factor `1/(2n+1)`.

## Main results
- `half_log_div_le_sum_range_add_div`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Real Filter Finset
open scoped Topology

/-- The tail of the series of `artanh` after `n` terms is at most
`x^{2n+1}/((2n+1)(1 - x²))`. -/
theorem half_log_div_le_sum_range_add_div {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) :
    1 / 2 * log ((1 + x) / (1 - x))
      ≤ (∑ i ∈ range n, x ^ (2 * i + 1) / (2 * i + 1))
        + x ^ (2 * n + 1) / ((2 * n + 1) * (1 - x ^ 2)) := by
  have hx2 : x ^ 2 < 1 := pow_lt_one₀ h0 h1 two_ne_zero
  have hμ : 0 < 1 - x ^ 2 := sub_pos.2 hx2
  -- the next `K` terms are bounded by a geometric series
  have hmid : ∀ K, ∑ i ∈ range K, x ^ (2 * (n + i) + 1) / (2 * ((n + i : ℕ) : ℝ) + 1)
      ≤ x ^ (2 * n + 1) / ((2 * n + 1) * (1 - x ^ 2)) := by
    intro K
    have h2 : ∑ i ∈ range K, x ^ (2 * (n + i) + 1) / (2 * ((n + i : ℕ) : ℝ) + 1)
        ≤ ∑ i ∈ range K, x ^ (2 * n + 1) / (2 * n + 1) * (x ^ 2) ^ i := by
      refine sum_le_sum fun i _ => ?_
      rw [show 2 * (n + i) + 1 = 2 * n + 1 + 2 * i by ring, pow_add, pow_mul,
        div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      push_cast
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    have h3 : ∑ i ∈ range K, (x ^ 2) ^ i ≤ (1 - x ^ 2)⁻¹ := by
      rw [← tsum_geometric_of_lt_one (sq_nonneg x) hx2]
      exact (summable_geometric_of_lt_one (sq_nonneg x) hx2).sum_le_tsum _
        fun i _ => by positivity
    refine h2.trans ?_
    rw [← mul_sum, ← div_div, div_eq_mul_inv (x ^ (2 * n + 1) / (2 * n + 1))]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  -- and the rest tends to zero
  have hlim : Tendsto (fun K => (∑ i ∈ range n, x ^ (2 * i + 1) / (2 * i + 1))
      + x ^ (2 * n + 1) / ((2 * n + 1) * (1 - x ^ 2))
      + x ^ (2 * (n + K) + 1) / (1 - x ^ 2)) atTop
      (𝓝 ((∑ i ∈ range n, x ^ (2 * i + 1) / (2 * i + 1))
        + x ^ (2 * n + 1) / ((2 * n + 1) * (1 - x ^ 2)) + 0)) := by
    refine tendsto_const_nhds.add ?_
    have h2 : Tendsto (fun K => x ^ (2 * n + 1) * (x ^ 2) ^ K / (1 - x ^ 2)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg x) hx2).const_mul
        (x ^ (2 * n + 1))).div_const (1 - x ^ 2)
    refine h2.congr fun K => ?_
    rw [← pow_mul, ← pow_add]
    ring_nf
  rw [add_zero] at hlim
  refine ge_of_tendsto' hlim fun K => ?_
  refine (log_div_le_sum_range_add h0 h1 (n + K)).trans ?_
  rw [sum_range_add]
  exact add_le_add (add_le_add le_rfl (hmid K)) le_rfl

end PhysicsMath.Mathematics
