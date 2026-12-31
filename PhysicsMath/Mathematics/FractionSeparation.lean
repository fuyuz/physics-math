module

public import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Fractions with small denominators are far apart

## Main results
- `one_div_sq_le_abs_sub`: two different fractions with denominators at most `R` differ by at least
  `1/R²`
- `eq_of_abs_sub_le`: within `1/(2N)` of a number there is at most one fraction with a denominator
  at most `R`, if `R² < N`
- `exists_eq_convergent_of_abs_sub_le`: it is a convergent of the continued fraction (Legendre)
-/

@[expose] public section

namespace PhysicsMath.Mathematics

/-- Two different fractions with denominators at most `R` differ by at least `1/R²`. -/
theorem one_div_sq_le_abs_sub {q q' : ℚ} {R : ℕ} (hq : q.den ≤ R) (hq' : q'.den ≤ R)
    (h : q ≠ q') : 1 / (R : ℚ) ^ 2 ≤ |q - q'| := by
  have hd : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have hd' : (0 : ℚ) < q'.den := by exact_mod_cast q'.den_pos
  set z : ℤ := q.num * q'.den - q'.num * q.den with hz
  have hsub : q - q' = (z : ℚ) / (q.den * q'.den) := by
    conv_lhs => rw [← q.num_div_den, ← q'.num_div_den]
    rw [hz]
    push_cast
    field_simp
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, zero_div, sub_eq_zero] at hsub
    exact h hsub
  have h1 : (1 : ℚ) ≤ |(z : ℚ)| := by exact_mod_cast Int.one_le_abs hz0
  have hRR : (q.den : ℚ) * q'.den ≤ (R : ℚ) ^ 2 := by
    rw [sq]
    exact mul_le_mul (by exact_mod_cast hq) (by exact_mod_cast hq') hd'.le (Nat.cast_nonneg _)
  rw [hsub, abs_div, abs_of_pos (mul_pos hd hd')]
  exact div_le_div₀ (abs_nonneg _) h1 (mul_pos hd hd') hRR

/-- **Within `1/(2N)` of `x` there is at most one fraction with a denominator at most `R`**, if
`R² < N`. -/
theorem eq_of_abs_sub_le {x : ℝ} {q q' : ℚ} {R N : ℕ} (hq : q.den ≤ R) (hq' : q'.den ≤ R)
    (hN : R ^ 2 < N) (h : |x - q| ≤ 1 / (2 * N)) (h' : |x - q'| ≤ 1 / (2 * N)) : q = q' := by
  by_contra hne
  have hR : (0 : ℝ) < R := by exact_mod_cast q.den_pos.trans_le hq
  have h1 : 1 / (R : ℝ) ^ 2 ≤ |(q : ℝ) - q'| := by
    have h2 := (Rat.cast_le (K := ℝ)).mpr (one_div_sq_le_abs_sub hq hq' hne)
    simpa using h2
  have h3 : |(q : ℝ) - q'| ≤ 1 / N := by
    have h4 := abs_sub_le (q : ℝ) x q'
    rw [abs_sub_comm (q : ℝ) x] at h4
    have h5 : 1 / (2 * (N : ℝ)) + 1 / (2 * N) = 1 / N := by ring
    linarith
  have h6 : 1 / (N : ℝ) < 1 / (R : ℝ) ^ 2 :=
    one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast hN)
  linarith

/-- **Legendre**: a fraction within `1/(2N)` of `x` whose denominator squared is less than `N` is a
convergent of the continued fraction of `x`. -/
theorem exists_eq_convergent_of_abs_sub_le {x : ℝ} {q : ℚ} {N : ℕ} (hN : q.den ^ 2 < N)
    (h : |x - q| ≤ 1 / (2 * N)) : ∃ n, q = x.convergent n := by
  refine Real.exists_rat_eq_convergent (h.trans_lt ?_)
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  refine one_div_lt_one_div_of_lt (by positivity) ?_
  have : (q.den : ℝ) ^ 2 < N := by exact_mod_cast hN
  linarith

end PhysicsMath.Mathematics
