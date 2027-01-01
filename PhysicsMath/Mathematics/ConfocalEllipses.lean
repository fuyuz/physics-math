module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The two roots of `a β² - E β + b` and an ellipse

For `0 < b < a` the numbers `a β + b / β` with `‖β‖ = 1` form an ellipse with the half-axes
`a + b` and `a - b`. A point `E` lies strictly inside it exactly if both solutions of
`a β + b / β = E` lie in the open unit disc. The sum `∑ i ≤ n, β₁^i β₂^(n-i)` solves the
recursion with the characteristic roots `β₁`, `β₂`, also when they coincide. Pure mathematics; no
physical assumption is used.

## Main definitions
- `symmetricPowerSum β₁ β₂ n`

## Main results
- `symmetricPowerSum_add_two`, `norm_symmetricPowerSum_le`, `le_norm_symmetricPowerSum`
- `exists_add_eq_mul_eq`: two complex numbers with given sum and product
- `inside_ellipse_iff_roots`
-/

@[expose] public section

open Finset Complex

namespace PhysicsMath.Mathematics

/-- `∑ i ≤ n, β₁^i β₂^(n-i)`. -/
def symmetricPowerSum (β₁ β₂ : ℂ) (n : ℕ) : ℂ := ∑ i ∈ range (n + 1), β₁ ^ i * β₂ ^ (n - i)

variable (β₁ β₂ : ℂ)

@[simp]
theorem symmetricPowerSum_zero : symmetricPowerSum β₁ β₂ 0 = 1 := by simp [symmetricPowerSum]

theorem symmetricPowerSum_one : symmetricPowerSum β₁ β₂ 1 = β₁ + β₂ := by
  simp [symmetricPowerSum, sum_range_succ, add_comm]

theorem symmetricPowerSum_succ (n : ℕ) :
    symmetricPowerSum β₁ β₂ (n + 1) = β₂ * symmetricPowerSum β₁ β₂ n + β₁ ^ (n + 1) := by
  rw [symmetricPowerSum, symmetricPowerSum, sum_range_succ, Nat.sub_self, pow_zero, mul_one,
    mul_sum]
  refine congrArg (· + _) (sum_congr rfl fun i hi => ?_)
  rw [mem_range] at hi
  rw [Nat.sub_add_comm (Nat.le_of_lt_succ hi), pow_succ]
  ring

/-- The recursion with the characteristic roots `β₁` and `β₂`. -/
theorem symmetricPowerSum_add_two (n : ℕ) :
    symmetricPowerSum β₁ β₂ (n + 2)
      = (β₁ + β₂) * symmetricPowerSum β₁ β₂ (n + 1)
        - β₁ * β₂ * symmetricPowerSum β₁ β₂ n := by
  rw [symmetricPowerSum_succ β₁ β₂ (n + 1), symmetricPowerSum_succ β₁ β₂ n]
  ring

theorem symmetricPowerSum_mul_sub (n : ℕ) :
    symmetricPowerSum β₁ β₂ n * (β₁ - β₂) = β₁ ^ (n + 1) - β₂ ^ (n + 1) := by
  rw [← geom_sum₂_mul, symmetricPowerSum]
  simp only [Nat.add_sub_cancel]

theorem norm_symmetricPowerSum_le {β₁ β₂ : ℂ} {ρ : ℝ} (h₁ : ‖β₁‖ ≤ ρ) (h₂ : ‖β₂‖ ≤ ρ)
    (n : ℕ) : ‖symmetricPowerSum β₁ β₂ n‖ ≤ (n + 1) * ρ ^ n := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans h₁
  refine (norm_sum_le _ _).trans ?_
  have : ∀ i ∈ range (n + 1), ‖β₁ ^ i * β₂ ^ (n - i)‖ ≤ ρ ^ n := fun i hi => by
    rw [mem_range] at hi
    rw [norm_mul, norm_pow, norm_pow]
    calc ‖β₁‖ ^ i * ‖β₂‖ ^ (n - i) ≤ ρ ^ i * ρ ^ (n - i) := by gcongr
      _ = ρ ^ n := by rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ hi)]
  refine (sum_le_sum this).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add_one]

/-- With one root strictly larger than the other, the sum grows like the larger one. -/
theorem le_norm_symmetricPowerSum {β₁ β₂ : ℂ} (h : ‖β₂‖ < ‖β₁‖) (n : ℕ) :
    ‖β₁‖ ^ n * ((‖β₁‖ - ‖β₂‖) / (‖β₁‖ + ‖β₂‖)) ≤ ‖symmetricPowerSum β₁ β₂ n‖ := by
  have hpos : 0 < ‖β₁‖ + ‖β₂‖ := by
    have := (norm_nonneg β₂).trans_lt h
    positivity
  rw [← mul_div_assoc, div_le_iff₀ hpos]
  have h1 : ‖β₁‖ ^ (n + 1) - ‖β₂‖ ^ (n + 1)
      ≤ ‖symmetricPowerSum β₁ β₂ n‖ * ‖β₁ - β₂‖ := by
    rw [← norm_mul, symmetricPowerSum_mul_sub, ← norm_pow, ← norm_pow]
    exact norm_sub_norm_le _ _
  have h2 : ‖β₁‖ ^ n * (‖β₁‖ - ‖β₂‖) ≤ ‖β₁‖ ^ (n + 1) - ‖β₂‖ ^ (n + 1) := by
    have : ‖β₂‖ ^ n * ‖β₂‖ ≤ ‖β₁‖ ^ n * ‖β₂‖ := by gcongr
    rw [pow_succ, pow_succ]
    linarith
  exact h2.trans (h1.trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)))

/-- There are two complex numbers with the sum `s` and the product `p`. -/
theorem exists_add_eq_mul_eq (s p : ℂ) : ∃ β₁ β₂ : ℂ, β₁ + β₂ = s ∧ β₁ * β₂ = p := by
  obtain ⟨d, hd⟩ := IsAlgClosed.isSquare (s ^ 2 - 4 * p)
  exact ⟨(s + d) / 2, (s - d) / 2, by ring, by linear_combination hd / 4⟩

/-- The real part of `a β + b / β` in polar coordinates of `β`. -/
private theorem re_mul_add_div (a b : ℝ) (β : ℂ) :
    ((a : ℂ) * β + b / β).re = (a * ‖β‖ + b / ‖β‖) * Real.cos β.arg := by
  rcases eq_or_ne β 0 with rfl | hβ
  · simp
  have : ‖β‖ ≠ 0 := norm_ne_zero_iff.2 hβ
  rw [add_re, re_ofReal_mul, div_eq_mul_inv, re_ofReal_mul, inv_re, normSq_eq_norm_sq,
    ← norm_mul_cos_arg β]
  field_simp

/-- The imaginary part of `a β + b / β` in polar coordinates of `β`. -/
private theorem im_mul_add_div (a b : ℝ) (β : ℂ) :
    ((a : ℂ) * β + b / β).im = (a * ‖β‖ - b / ‖β‖) * Real.sin β.arg := by
  rcases eq_or_ne β 0 with rfl | hβ
  · simp
  have : ‖β‖ ≠ 0 := norm_ne_zero_iff.2 hβ
  rw [add_im, im_ofReal_mul, div_eq_mul_inv, im_ofReal_mul, inv_im, normSq_eq_norm_sq,
    ← norm_mul_sin_arg β]
  field_simp
  ring

private theorem ellipse_of_root {a b : ℝ} (hb : 0 < b) (hab : b < a) {E β : ℂ}
    (hβ : (a : ℂ) * β ^ 2 - E * β + b = 0) (hmax : b / a ≤ ‖β‖ ^ 2) :
    ((E.re / (a + b)) ^ 2 + (E.im / (a - b)) ^ 2 < 1 ↔ ‖β‖ < 1) ∧
      (1 < ‖β‖ → 1 < (E.re / (a + b)) ^ 2 + (E.im / (a - b)) ^ 2) := by
  have ha : 0 < a := hb.trans hab
  have hab' : 0 < a - b := sub_pos.mpr hab
  have hapb : 0 < a + b := add_pos ha hb
  have hρ : 0 < ‖β‖ :=
    (norm_nonneg β).lt_of_ne' ((sq_pos_iff.1 ((div_pos hb ha).trans_le hmax)))
  have hβ0 : β ≠ 0 := norm_pos_iff.mp hρ
  have hE : E = a * β + b / β := by
    field_simp
    linear_combination -hβ
  -- the two half-axes of the ellipse of the radius `ρ = ‖β‖`, in units of those for `ρ = 1`
  set ρ := ‖β‖ with hρdef
  set x := (a * ρ + b / ρ) / (a + b) with hx
  set y := (a * ρ - b / ρ) / (a - b) with hy
  have hform : (E.re / (a + b)) ^ 2 + (E.im / (a - b)) ^ 2
      = Real.cos β.arg ^ 2 * x ^ 2 + Real.sin β.arg ^ 2 * y ^ 2 := by
    rw [hE, re_mul_add_div, im_mul_add_div, ← hρdef, hx, hy]
    ring
  have hmax' : b ≤ a * ρ ^ 2 := by
    rw [div_le_iff₀ ha] at hmax
    linarith
  have hy0 : 0 ≤ y := by
    refine div_nonneg ?_ hab'.le
    rw [sub_nonneg, div_le_iff₀ hρ]
    linear_combination hmax'
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x - 1 = (ρ - 1) * (a * ρ - b) / (ρ * (a + b)) := by
    rw [hx]
    field_simp
    ring
  have hy1 : y - 1 = (ρ - 1) * (a * ρ + b) / (ρ * (a - b)) := by
    rw [hy]
    field_simp
    ring
  have hgt : 1 < ρ → 1 < (E.re / (a + b)) ^ 2 + (E.im / (a - b)) ^ 2 := fun h => by
    have h1 : 0 < a * ρ - b := by nlinarith
    have h2 : 0 < ρ - 1 := sub_pos.mpr h
    have hxgt : 1 < x := by
      rw [← sub_pos, hx1]
      positivity
    have hygt : 1 < y := by
      rw [← sub_pos, hy1]
      positivity
    rw [hform]
    exact convex_Ioi (1 : ℝ) (one_lt_pow₀ hxgt two_ne_zero) (one_lt_pow₀ hygt two_ne_zero)
      (sq_nonneg _) (sq_nonneg _) (Real.cos_sq_add_sin_sq _)
  refine ⟨?_, hgt⟩
  rcases lt_trichotomy ρ 1 with h | h | h
  · have h1 : 0 < a * ρ - b := by
      have : b * ρ < b := mul_lt_of_lt_one_right hb h
      nlinarith [mul_lt_mul_of_pos_right h (mul_pos ha hρ)]
    have hxlt : x < 1 := by
      rw [← sub_neg, hx1]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr h) h1) (by positivity)
    have hylt : y < 1 := by
      rw [← sub_neg, hy1]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr h) (by positivity))
        (by positivity)
    refine iff_of_true ?_ h
    rw [hform]
    exact convex_Iio (1 : ℝ) (pow_lt_one₀ hx0 hxlt two_ne_zero)
      (pow_lt_one₀ hy0 hylt two_ne_zero) (sq_nonneg _) (sq_nonneg _) (Real.cos_sq_add_sin_sq _)
  · have hx' : x = 1 := by rw [← sub_eq_zero, hx1, h, sub_self, zero_mul, zero_div]
    have hy' : y = 1 := by rw [← sub_eq_zero, hy1, h, sub_self, zero_mul, zero_div]
    refine iff_of_false ?_ h.not_lt
    rw [hform, hx', hy', one_pow, mul_one, mul_one, Real.cos_sq_add_sin_sq]
    exact lt_irrefl 1
  · exact iff_of_false (hgt h).not_gt h.not_gt

/-- **Inside the ellipse both roots are in the unit disc**: for `0 < b < a` and the two roots
`β₁`, `β₂` of `a β² - E β + b`, labelled with `‖β₂‖ ≤ ‖β₁‖`, the point `E` is strictly inside the
ellipse with the half-axes `a + b`, `a - b` iff `‖β₁‖ < 1`; if `‖β₁‖ > 1` it is strictly
outside. -/
theorem inside_ellipse_iff_roots {a b : ℝ} (hb : 0 < b) (hab : b < a) {E β₁ β₂ : ℂ}
    (hs : β₁ + β₂ = E / a) (hp : β₁ * β₂ = b / a) (h : ‖β₂‖ ≤ ‖β₁‖) :
    ((E.re / (a + b)) ^ 2 + (E.im / (a - b)) ^ 2 < 1 ↔ ‖β₁‖ < 1) ∧
      (1 < ‖β₁‖ → 1 < (E.re / (a + b)) ^ 2 + (E.im / (a - b)) ^ 2) := by
  have ha : 0 < a := hb.trans hab
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  refine ellipse_of_root hb hab ?_ ?_
  · have e1 : (a : ℂ) * (β₁ + β₂) = E := by rw [hs, mul_div_cancel₀ _ ha']
    have e2 : (a : ℂ) * (β₁ * β₂) = b := by rw [hp, mul_div_cancel₀ _ ha']
    linear_combination β₁ * e1 - e2
  · have h1 : ‖β₁‖ * ‖β₂‖ = b / a := by
      rw [← norm_mul, hp, norm_div, norm_real, norm_real, Real.norm_of_nonneg hb.le,
        Real.norm_of_nonneg ha.le]
    rw [← h1, sq]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

end PhysicsMath.Mathematics
