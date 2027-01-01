module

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

private theorem ellipse_of_root {a b : ℝ} (hb : 0 < b) (hab : b < a) {E β : ℂ}
    (hβ : (a : ℂ) * β ^ 2 - E * β + b = 0) (hmax : b / a ≤ ‖β‖ ^ 2) :
    ((E.re / (a + b)) ^ 2 + (E.im / (a - b)) ^ 2 < 1 ↔ ‖β‖ < 1) ∧
      (1 < ‖β‖ → 1 < (E.re / (a + b)) ^ 2 + (E.im / (a - b)) ^ 2) := by
  have ha : 0 < a := hb.trans hab
  set ρ := ‖β‖ with hρdef
  have hρ : 0 < ρ := by
    have : 0 < ρ ^ 2 := (div_pos hb ha).trans_le hmax
    refine lt_of_le_of_ne (norm_nonneg _) fun h => ?_
    have h0 : ρ = 0 := h.symm
    rw [h0, zero_pow two_ne_zero] at this
    exact lt_irrefl _ this
  have hβ0 : β ≠ 0 := norm_pos_iff.mp hρ
  have hmax' : b ≤ a * ρ ^ 2 := by
    rw [div_le_iff₀ ha] at hmax
    linarith
  have hE : E = a * β + b / β := by
    field_simp
    linear_combination -hβ
  have hns : normSq β = ρ ^ 2 := normSq_eq_norm_sq β
  set c := β.re / ρ with hc
  set s := β.im / ρ with hs
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have h := normSq_apply β
    rw [hns] at h
    rw [hc, hs]
    field_simp
    linear_combination -h
  set A := a * ρ + b / ρ with hA
  set B := a * ρ - b / ρ with hB
  have hx : E.re = c * A := by
    rw [hE, add_re, re_ofReal_mul, div_eq_mul_inv, re_ofReal_mul, inv_re, hns, hc, hA]
    field_simp
  have hy : E.im = s * B := by
    rw [hE, add_im, im_ofReal_mul, div_eq_mul_inv, im_ofReal_mul, inv_im, hns, hs, hB]
    field_simp
    ring
  have hB0 : 0 ≤ B := by
    rw [hB, sub_nonneg, div_le_iff₀ hρ]
    linear_combination hmax'
  have hform : (E.re / (a + b)) ^ 2 + (E.im / (a - b)) ^ 2
      = c ^ 2 * (A / (a + b)) ^ 2 + s ^ 2 * (B / (a - b)) ^ 2 := by
    rw [hx, hy]
    ring
  have hab' : 0 < a - b := sub_pos.mpr hab
  have hapb : 0 < a + b := add_pos ha hb
  have hAa : A - (a + b) = (ρ - 1) * (a * ρ - b) / ρ := by
    rw [hA]
    field_simp
    ring
  have hBb : B - (a - b) = (ρ - 1) * (a * ρ + b) / ρ := by
    rw [hB]
    field_simp
    ring
  have hge : 1 ≤ ρ → 1 ≤ A / (a + b) ∧ 1 ≤ B / (a - b) := fun h => by
    have h1 : 0 ≤ a * ρ - b := by nlinarith
    have h2 : 0 ≤ ρ - 1 := sub_nonneg.mpr h
    refine ⟨(one_le_div hapb).mpr (sub_nonneg.mp ?_), (one_le_div hab').mpr (sub_nonneg.mp ?_)⟩
    · rw [hAa]; positivity
    · rw [hBb]; positivity
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · by_contra h1
    obtain ⟨h2, h3⟩ := hge (not_lt.mp h1)
    rw [hform] at h
    have e2 := one_le_pow₀ h2 (n := 2)
    have e3 := one_le_pow₀ h3 (n := 2)
    nlinarith [sq_nonneg c, sq_nonneg s]
  · have h1 : 0 < a * ρ - b := by
      have : b * ρ < b := mul_lt_of_lt_one_right hb h
      nlinarith [mul_lt_mul_of_pos_right h (mul_pos ha hρ)]
    have hAlt : A / (a + b) < 1 := by
      rw [div_lt_one hapb, ← sub_neg, hAa]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr h) h1) hρ
    have hBlt : B / (a - b) < 1 := by
      rw [div_lt_one hab', ← sub_neg, hBb]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr h) (by positivity)) hρ
    have hA0 : 0 ≤ A / (a + b) := by positivity
    have hB0' : 0 ≤ B / (a - b) := div_nonneg hB0 hab'.le
    have e2 := pow_lt_one₀ hA0 hAlt two_ne_zero
    have e3 := pow_lt_one₀ hB0' hBlt two_ne_zero
    rw [hform]
    rcases eq_or_lt_of_le (sq_nonneg c) with h0 | h0
    · rw [← h0] at hcs ⊢
      rw [zero_add] at hcs
      rw [zero_mul, zero_add, hcs, one_mul]
      exact e3
    · nlinarith [mul_lt_mul_of_pos_left e2 h0, mul_le_mul_of_nonneg_left e3.le (sq_nonneg s)]
  · obtain ⟨h2, h3⟩ := hge h.le
    have h4 : 1 < A / (a + b) := by
      rw [one_lt_div hapb, ← sub_pos, hAa]
      have : 0 < a * ρ - b := by nlinarith
      exact div_pos (mul_pos (sub_pos.mpr h) this) hρ
    have h5 : 1 < B / (a - b) := by
      rw [one_lt_div hab', ← sub_pos, hBb]
      exact div_pos (mul_pos (sub_pos.mpr h) (by positivity)) hρ
    have e2 := one_lt_pow₀ h4 two_ne_zero
    have e3 := one_lt_pow₀ h5 two_ne_zero
    rw [hform]
    rcases eq_or_lt_of_le (sq_nonneg c) with h0 | h0
    · rw [← h0] at hcs ⊢
      rw [zero_add] at hcs
      rw [zero_mul, zero_add, hcs, one_mul]
      exact e3
    · nlinarith [mul_lt_mul_of_pos_left e2 h0, mul_le_mul_of_nonneg_left e3.le (sq_nonneg s)]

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
