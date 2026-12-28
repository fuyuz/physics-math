module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The largest exponent of a sum of exponentials

For finitely many `c k > 0`, `T log (∑ₖ c k e^{a k / T}) → maxₖ a k` as `T → 0⁺`. Pure analysis;
no physical assumption is used.

## Main results
- `tendsto_mul_log_sum_mul_exp_div`
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace PhysicsMath.Mathematics

/-- `T log (∑ₖ c k e^{a k / T}) → maxₖ a k` as `T → 0⁺`, for positive coefficients. -/
theorem tendsto_mul_log_sum_mul_exp_div {κ : Type*} {s : Finset κ} (hs : s.Nonempty)
    {a c : κ → ℝ} (hc : ∀ k ∈ s, 0 < c k) :
    Tendsto (fun T => T * Real.log (∑ k ∈ s, c k * Real.exp (a k / T))) (𝓝[>] 0)
      (𝓝 (s.sup' hs a)) := by
  set M := s.sup' hs a with hM
  set C := ∑ k ∈ s, c k with hC
  obtain ⟨m, hm, hma⟩ := s.exists_mem_eq_sup' hs a
  have hC0 : 0 < C := sum_pos hc hs
  have h0 : Tendsto (fun T : ℝ => T) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlim : ∀ x : ℝ, Tendsto (fun T : ℝ => T * Real.log x + M) (𝓝[>] 0) (𝓝 M) := fun x => by
    simpa using (h0.mul_const (Real.log x)).add_const M
  -- the sum lies between one term and all terms with the largest exponent
  have hlog : ∀ x T : ℝ, 0 < x → 0 < T → T * Real.log (x * Real.exp (M / T)) = T * Real.log x + M :=
    fun x T hx hT => by
      rw [Real.log_mul hx.ne' (Real.exp_ne_zero _), Real.log_exp, mul_add, mul_div_cancel₀ _ hT.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim (c m)) (hlim C) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
    rw [← hlog _ _ (hc m hm) hT]
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (mul_pos (hc m hm) (Real.exp_pos _)) ?_)
      hT.le
    rw [hM, hma]
    exact single_le_sum (f := fun k => c k * Real.exp (a k / T))
      (fun k hk => (mul_pos (hc k hk) (Real.exp_pos _)).le) hm
  · filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
    rw [← hlog _ _ hC0 hT]
    have hpos : 0 < ∑ k ∈ s, c k * Real.exp (a k / T) :=
      sum_pos (fun k hk => mul_pos (hc k hk) (Real.exp_pos _)) hs
    refine mul_le_mul_of_nonneg_left (Real.log_le_log hpos ?_) hT.le
    rw [hC, sum_mul]
    exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (div_le_div_of_nonneg_right (le_sup' a hk) hT.le)) (hc k hk).le

end PhysicsMath.Mathematics
