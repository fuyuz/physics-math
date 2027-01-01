module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The maximum of `k sin x / (p + q cos x)`

For `|q| < p` the function `x ↦ k sin x / (p + q cos x)` has the largest value
`|k| / √(p² - q²)`, taken where `cos x = -q/p`.

## Main results
- `isGreatest_range_mul_sin_div`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

/-- **The largest value of `k sin x / (p + q cos x)`** is `|k| / √(p² - q²)` if `|q| < p`. -/
theorem isGreatest_range_mul_sin_div (k : ℝ) {p q : ℝ} (h : |q| < p) :
    IsGreatest (Set.range fun x => k * Real.sin x / (p + q * Real.cos x))
      (|k| / √(p ^ 2 - q ^ 2)) := by
  have hp : 0 < p := (abs_nonneg q).trans_lt h
  have hD : 0 < p ^ 2 - q ^ 2 := sub_pos.2 (sq_lt_sq.2 (by rwa [abs_of_pos hp]))
  have hsD : 0 < √(p ^ 2 - q ^ 2) := Real.sqrt_pos.2 hD
  have hden : ∀ x, 0 < p + q * Real.cos x := fun x => by
    have : |q * Real.cos x| ≤ |q| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    linarith [(abs_le.1 this).1]
  constructor
  · set x := Real.arccos (-q / p) with hx
    have hq : |-q / p| ≤ 1 := by
      rw [abs_div, abs_neg, abs_of_pos hp, div_le_one hp]
      exact h.le
    have hcos : Real.cos x = -q / p := Real.cos_arccos (abs_le.1 hq).1 (abs_le.1 hq).2
    have hsin : Real.sin x = √(p ^ 2 - q ^ 2) / p := by
      have e : 1 - (-q / p) ^ 2 = (p ^ 2 - q ^ 2) / p ^ 2 := by
        field_simp
      rw [hx, Real.sin_arccos, e, Real.sqrt_div hD.le, Real.sqrt_sq hp.le]
    have hval : k * Real.sin x / (p + q * Real.cos x) = k / √(p ^ 2 - q ^ 2) := by
      have e : p + q * (-q / p) = √(p ^ 2 - q ^ 2) ^ 2 / p := by
        rw [Real.sq_sqrt hD.le]
        field_simp
        ring
      rw [hsin, hcos, e]
      field_simp
    rcases abs_choice k with hk | hk
    · exact ⟨x, by rw [hk]; exact hval⟩
    · refine ⟨-x, ?_⟩
      simp only [Real.sin_neg, Real.cos_neg, mul_neg, neg_div, hval, hk]
  · rintro _ ⟨x, rfl⟩
    have key : |Real.sin x| * √(p ^ 2 - q ^ 2) ≤ p + q * Real.cos x := by
      refine (sq_le_sq₀ (by positivity) (hden x).le).1 ?_
      have e : (p + q * Real.cos x) ^ 2 - (|Real.sin x| * √(p ^ 2 - q ^ 2)) ^ 2
          = (p * Real.cos x + q) ^ 2 := by
        rw [mul_pow, sq_abs, Real.sq_sqrt hD.le]
        linear_combination (q ^ 2 - p ^ 2) * Real.sin_sq_add_cos_sq x
      linarith [sq_nonneg (p * Real.cos x + q)]
    rw [div_le_div_iff₀ (hden x) hsD]
    calc k * Real.sin x * √(p ^ 2 - q ^ 2)
        ≤ |k * Real.sin x * √(p ^ 2 - q ^ 2)| := le_abs_self _
      _ = |k| * (|Real.sin x| * √(p ^ 2 - q ^ 2)) := by
        rw [abs_mul, abs_mul, abs_of_pos hsD, mul_assoc]
      _ ≤ |k| * (p + q * Real.cos x) := mul_le_mul_of_nonneg_left key (abs_nonneg _)

end PhysicsMath.Mathematics
