module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# The amplitude `(1 - n)/(1 + n)` for imaginary `n`

The equations `1 + r = t`, `1 - r = n t` with a purely imaginary `n` have exactly one solution,
and it has `‖r‖ = 1`. Pure mathematics; no physical assumption is used.

## Main results
- `add_eq_and_sub_eq_iff`, `norm_one_sub_div_one_add`
-/

@[expose] public section

open Complex
open scoped ComplexConjugate

namespace PhysicsMath.Mathematics

theorem one_add_ne_zero_of_re_eq_zero {n : ℂ} (hn : n.re = 0) : 1 + n ≠ 0 := fun h => by
  have := congrArg re h
  simp [hn] at this

/-- The solution of `1 + r = t`, `1 - r = n t`. -/
theorem add_eq_and_sub_eq_iff {n r t : ℂ} (hn : 1 + n ≠ 0) :
    (1 + r = t ∧ 1 - r = n * t) ↔ r = (1 - n) / (1 + n) ∧ t = 2 / (1 + n) := by
  rw [eq_div_iff hn, eq_div_iff hn]
  constructor
  · rintro ⟨ha, hb⟩
    exact ⟨by linear_combination -hb + n * ha, by linear_combination -ha - hb⟩
  · rintro ⟨ha, hb⟩
    have hr : 1 + r = t := by
      refine mul_right_cancel₀ hn ?_
      linear_combination ha - hb
    exact ⟨hr, by linear_combination -ha + n * hr⟩

theorem norm_one_sub_div_one_add {n : ℂ} (hn : n.re = 0) : ‖(1 - n) / (1 + n)‖ = 1 := by
  have hc : conj (1 + n) = 1 - n := by
    have : conj n = -n := by
      refine Complex.ext ?_ ?_
      · simp [hn]
      · simp
    rw [map_add, map_one, this, ← sub_eq_add_neg]
  rw [← hc, norm_div, RCLike.norm_conj,
    div_self (norm_ne_zero_iff.mpr (one_add_ne_zero_of_re_eq_zero hn))]

end PhysicsMath.Mathematics
