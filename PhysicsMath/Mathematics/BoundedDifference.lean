module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Sequences with a bounded difference

Two sequences that differ by a bounded amount have the same limit of the mean per term `F N / N`.
Pure analysis; no physical assumption is used.

## Main results
- `tendsto_div_of_abs_sub_le`: `|F N - G N| ≤ C` and `G N / (N + 1) → l` give
  `F N / (N + 1) → l`
-/

@[expose] public section

open Filter
open scoped Topology

namespace PhysicsMath.Mathematics

/-- A bounded difference does not change the limit of `G N / (N + 1)`. -/
theorem tendsto_div_of_abs_sub_le {F G : ℕ → ℝ} {l C : ℝ}
    (hG : Tendsto (fun N : ℕ => G N / (N + 1 : ℕ)) atTop (𝓝 l)) (h : ∀ N, |F N - G N| ≤ C) :
    Tendsto (fun N : ℕ => F N / (N + 1 : ℕ)) atTop (𝓝 l) := by
  have hd : Tendsto (fun N : ℕ => F N / (N + 1 : ℕ) - G N / (N + 1 : ℕ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun N : ℕ => C * (1 / ((N : ℝ) + 1))) (fun N => ?_) ?_
    · rw [Real.norm_eq_abs, ← sub_div, abs_div, Nat.abs_cast, mul_one_div, ← Nat.cast_add_one]
      exact div_le_div_of_nonneg_right (h N) (Nat.cast_nonneg _)
    · simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
  simpa using hd.add hG

end PhysicsMath.Mathematics
