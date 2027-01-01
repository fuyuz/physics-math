module

public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The pointwise inequality behind the cost of a clock

An inequality between elementary functions of two numbers `C > 1` and `H ≥ 1`, which depends on a
parameter `0 < r ≤ 1`. In `SlopeCycleTurn.lean` it compares the integrand of the cost of a clock
with the integrand `X'² - X²` of Wirtinger's inequality, where `X` is `C - τ H² / C` up to a
constant. There `C² - 1` is the weight of a point of the cycle, `H² - 1` the weight of two antipodal
points, and `r = (λ_R/λ_I)²`. Pure mathematics; no physical assumption is used.

The inequality is a quadratic polynomial in `s`. Its discriminant is a negative multiple of a
polynomial in `C`, `H` and `t`, where `1/r = t² + 4t + 1` and `τ = 1 + t`. This polynomial vanishes
for `t = 0` and for `C² = H² = 1 + r`. To show that it is not negative, let `S = (C ∧ H)²/r` and
`1 + z = (C ∨ H)/(C ∧ H)`, and expand in `w = S - (1/r + 1) ≥ -1`. After the subtraction of a square
that vanishes at the double zero, all coefficients are polynomials in `t` and `z` with nonnegative
coefficients. The numbers in the multiplier `l` and in the squares were found by a computer search;
the proof does not depend on how they were found.

## Main definitions
- `clockForm r τ H l C s`: the quadratic polynomial in `s`

## Main results
- `exists_clock_comparison`: it is not negative for suitable `τ` and `l`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

/-- The discriminant as a polynomial in `x = D C²`, `y = D H²` and `s = D C H`, where
`D = t² + 4t + 1`. -/
private def clockGap (t x y s : ℝ) : ℝ :=
  let D := t ^ 2 + 4 * t + 1
  let K := 4 * t ^ 2 + 9 * t + 3
  let n := 7 * t ^ 2 + 12 * t + 6
  4 * (x + (1 + t) * y) ^ 2 * (x ^ 2 * (2 * x + 1 - D) * K ^ 2
      + (x - D) * ((D + 1) * x * ((D + 3) * K + n * (y - (D + 1))) * K
        + (D * (x - (1 + t) * y + t * s) ^ 2 - (x + (1 + t) * y) ^ 2) * K ^ 2))
    - (D + 1) * x ^ 3 * ((2 * x + 1 - D) * K + ((D + 3) * K + n * (y - (D + 1)))) ^ 2

/-- The coefficient of `w ^ 0` in `clockGap_eq`. -/
private def coeffZero (t a b c : ℝ) : ℝ :=
  let D := t ^ 2 + 4 * t + 1
  let K := 4 * t ^ 2 + 9 * t + 3
  let n := 7 * t ^ 2 + 12 * t + 6
  4 * (a + (1 + t) * b) ^ 2 * ((D + 1) * a ^ 2 * (2 * (D + 1) * a + 1 - D) * K ^ 2
      + ((D + 1) * a - D) * ((D + 1) * a * ((D + 3) * K + n * ((D + 1) * (b - 1))) * K
        + (D + 1) * (D * (a - (1 + t) * b + t * c) ^ 2 - (a + (1 + t) * b) ^ 2) * K ^ 2))
    - (D + 1) * a ^ 3 * ((2 * (D + 1) * a + 1 - D) * K
      + ((D + 3) * K + n * ((D + 1) * (b - 1)))) ^ 2

/-- The coefficient of `w ^ 1` in `clockGap_eq`. -/
private def coeffOne (t a b c : ℝ) : ℝ :=
  let D := t ^ 2 + 4 * t + 1
  let K := 4 * t ^ 2 + 9 * t + 3
  let n := 7 * t ^ 2 + 12 * t + 6
  4 * (a + (1 + t) * b) ^ 2 * ((a ^ 2 * (2 * (D + 1) * a + 1 - D) + 2 * (D + 1) * a ^ 3) * K ^ 2
      + a * ((D + 1) * a * ((D + 3) * K + n * ((D + 1) * (b - 1))) * K
        + (D + 1) * (D * (a - (1 + t) * b + t * c) ^ 2 - (a + (1 + t) * b) ^ 2) * K ^ 2)
      + ((D + 1) * a - D) * ((D + 1) * a * (n * b) * K
        + (D * (a - (1 + t) * b + t * c) ^ 2 - (a + (1 + t) * b) ^ 2) * K ^ 2))
    - 2 * (D + 1) * a ^ 3 * ((2 * (D + 1) * a + 1 - D) * K
      + ((D + 3) * K + n * ((D + 1) * (b - 1)))) * (2 * a * K + n * b)

/-- The coefficient of `w ^ 2` in `clockGap_eq`. -/
private def coeffTwo (t a b c : ℝ) : ℝ :=
  let D := t ^ 2 + 4 * t + 1
  let K := 4 * t ^ 2 + 9 * t + 3
  let n := 7 * t ^ 2 + 12 * t + 6
  4 * (a + (1 + t) * b) ^ 2 * (2 * a ^ 3 * K ^ 2 + a * ((D + 1) * a * (n * b) * K
        + (D * (a - (1 + t) * b + t * c) ^ 2 - (a + (1 + t) * b) ^ 2) * K ^ 2))
    - (D + 1) * a ^ 3 * (2 * a * K + n * b) ^ 2

/-- The expansion in `w`. -/
private theorem clockGap_eq (t w a b c : ℝ) :
    clockGap t ((t ^ 2 + 4 * t + 2 + w) * a) ((t ^ 2 + 4 * t + 2 + w) * b)
        ((t ^ 2 + 4 * t + 2 + w) * c)
      = (t ^ 2 + 4 * t + 2 + w) ^ 3
        * (coeffZero t a b c + coeffOne t a b c * w + coeffTwo t a b c * w ^ 2) := by
  simp only [clockGap, coeffZero, coeffOne, coeffTwo]
  have h1 : t ^ 2 + 4 * t + 2 + w = (t ^ 2 + 4 * t + 1) + 1 + w := by ring
  rw [h1]
  generalize t ^ 2 + 4 * t + 1 = D
  generalize 4 * t ^ 2 + 9 * t + 3 = K
  generalize 7 * t ^ 2 + 12 * t + 6 = n
  ring

/-- The factor of the squares that are subtracted. -/
private noncomputable def loss (t z : ℝ) : ℝ :=
  3 * t ^ 2 * (t ^ 2 + 4 * t + 2) * (16 * t ^ 4 + 116 * t ^ 3 + 261 * t ^ 2 + 212 * t + 40)
    * (1 + (t ^ 2 / 4 + t + 11 / 2) * z)

/-- For `C ≥ H` and `w ≤ 0` the square of `w + lossRoot t * z` is subtracted. -/
private noncomputable def lossRoot (t : ℝ) : ℝ := 5 / 2 * t ^ 2 + 9 * t + 4

/-! For `C ≥ H` and `-1 ≤ w ≤ 0` the quadratic form in `1 + w` and `-w` is used. -/

private theorem one_low_zero {t z : ℝ} (ht : 0 ≤ t) (hz : 0 ≤ z) :
    0 ≤ coeffZero t ((1 + z) ^ 2) 1 (1 + z) - loss t z * (lossRoot t * z) ^ 2 := by
  simp only [coeffZero, loss, lossRoot]
  ring_nf
  positivity

private theorem one_low_one {t z : ℝ} (ht : 0 ≤ t) (hz : 0 ≤ z) :
    0 ≤ 2 * coeffZero t ((1 + z) ^ 2) 1 (1 + z) - coeffOne t ((1 + z) ^ 2) 1 (1 + z)
      + 2 * loss t z * (lossRoot t * z) * (1 - lossRoot t * z) := by
  simp only [coeffZero, coeffOne, loss, lossRoot]
  ring_nf
  positivity

private theorem one_low_two {t z : ℝ} (ht : 0 ≤ t) (hz : 0 ≤ z) :
    0 ≤ coeffZero t ((1 + z) ^ 2) 1 (1 + z) - coeffOne t ((1 + z) ^ 2) 1 (1 + z)
      + coeffTwo t ((1 + z) ^ 2) 1 (1 + z) - loss t z * (1 - lossRoot t * z) ^ 2 := by
  simp only [coeffZero, coeffOne, coeffTwo, loss, lossRoot]
  ring_nf
  positivity

/-! For `C ≥ H` and `w ≥ 0`. -/

private theorem one_up_one {t z : ℝ} (ht : 0 ≤ t) (hz : 0 ≤ z) :
    0 ≤ coeffOne t ((1 + z) ^ 2) 1 (1 + z) := by
  simp only [coeffOne]
  ring_nf
  positivity

private theorem one_up_two {t z : ℝ} (ht : 0 ≤ t) (hz : 0 ≤ z) :
    0 ≤ coeffTwo t ((1 + z) ^ 2) 1 (1 + z) := by
  simp only [coeffTwo]
  ring_nf
  positivity

/-! For `C ≤ H` and `w ≥ 0`, with the square of `w - (t² + t) z`. -/

private theorem two_up_zero {t z : ℝ} (ht : 0 ≤ t) (hz : 0 ≤ z) :
    0 ≤ coeffZero t 1 ((1 + z) ^ 2) (1 + z) - loss t 0 * ((t ^ 2 + t) * z) ^ 2 := by
  simp only [coeffZero, loss]
  ring_nf
  positivity

private theorem two_up_one {t z : ℝ} (ht : 0 ≤ t) (hz : 0 ≤ z) :
    0 ≤ coeffOne t 1 ((1 + z) ^ 2) (1 + z) + 2 * loss t 0 * ((t ^ 2 + t) * z) := by
  simp only [coeffOne, loss]
  ring_nf
  positivity

private theorem two_up_two {t z : ℝ} (ht : 0 ≤ t) (hz : 0 ≤ z) :
    0 ≤ coeffTwo t 1 ((1 + z) ^ 2) (1 + z) - loss t 0 := by
  simp only [coeffTwo, loss]
  ring_nf
  positivity

/-! For `C ≤ H` and `-1 ≤ w ≤ 0`. -/

private theorem two_low_one {t z : ℝ} (ht : 0 ≤ t) (hz : 0 ≤ z) :
    0 ≤ 2 * coeffZero t 1 ((1 + z) ^ 2) (1 + z) - coeffOne t 1 ((1 + z) ^ 2) (1 + z) := by
  simp only [coeffZero, coeffOne]
  ring_nf
  positivity

private theorem two_low_two {t z : ℝ} (ht : 0 ≤ t) (hz : 0 ≤ z) :
    0 ≤ coeffZero t 1 ((1 + z) ^ 2) (1 + z) - coeffOne t 1 ((1 + z) ^ 2) (1 + z)
      + coeffTwo t 1 ((1 + z) ^ 2) (1 + z) := by
  simp only [coeffZero, coeffOne, coeffTwo]
  ring_nf
  positivity

private theorem loss_nonneg {t z : ℝ} (ht : 0 ≤ t) (hz : 0 ≤ z) : 0 ≤ loss t z := by
  unfold loss
  positivity

private theorem clockGap_nonneg_of_le {t S z : ℝ} (ht : 0 ≤ t) (hz : 0 ≤ z)
    (hS : t ^ 2 + 4 * t + 1 ≤ S) : 0 ≤ clockGap t (S * (1 + z) ^ 2) S (S * (1 + z)) := by
  obtain ⟨w, rfl⟩ : ∃ w, S = t ^ 2 + 4 * t + 2 + w := ⟨S - (t ^ 2 + 4 * t + 2), by ring⟩
  have h := clockGap_eq t w ((1 + z) ^ 2) 1 (1 + z)
  rw [mul_one] at h
  rw [h]
  have h0 := one_low_zero ht hz
  have hl := loss_nonneg ht hz
  have hS0 : 0 ≤ t ^ 2 + 4 * t + 2 + w := by nlinarith
  refine mul_nonneg (pow_nonneg hS0 3) ?_
  rcases le_total 0 w with hw | hw
  · have h1 := one_up_one ht hz
    have h2 := one_up_two ht hz
    have h3 := mul_nonneg hl (sq_nonneg (lossRoot t * z))
    have h4 := mul_nonneg h1 hw
    have h5 := mul_nonneg h2 (sq_nonneg w)
    linarith
  · have hw1 : 0 ≤ 1 + w := by linarith
    have hw0 := neg_nonneg.2 hw
    linear_combination (1 + w) ^ 2 * h0 + mul_nonneg (mul_nonneg hw1 hw0) (one_low_one ht hz)
      + w ^ 2 * one_low_two ht hz
      + mul_nonneg hl (sq_nonneg ((1 - lossRoot t * z) * -w - lossRoot t * z * (1 + w)))

private theorem clockGap_nonneg_of_ge {t S z : ℝ} (ht : 0 ≤ t) (hz : 0 ≤ z)
    (hS : t ^ 2 + 4 * t + 1 ≤ S) : 0 ≤ clockGap t S (S * (1 + z) ^ 2) (S * (1 + z)) := by
  obtain ⟨w, rfl⟩ : ∃ w, S = t ^ 2 + 4 * t + 2 + w := ⟨S - (t ^ 2 + 4 * t + 2), by ring⟩
  have h := clockGap_eq t w 1 ((1 + z) ^ 2) (1 + z)
  rw [mul_one] at h
  rw [h]
  have h0 := two_up_zero ht hz
  have hl := loss_nonneg ht le_rfl
  have hS0 : 0 ≤ t ^ 2 + 4 * t + 2 + w := by nlinarith
  refine mul_nonneg (pow_nonneg hS0 3) ?_
  rcases le_total 0 w with hw | hw
  · linear_combination h0 + mul_nonneg (two_up_one ht hz) hw + w ^ 2 * two_up_two ht hz
      + mul_nonneg hl (sq_nonneg (w - (t ^ 2 + t) * z))
  · have hw1 : 0 ≤ 1 + w := by linarith
    have hw0 := neg_nonneg.2 hw
    linear_combination (1 + w) ^ 2 * h0 + mul_nonneg (mul_nonneg hw1 hw0) (two_low_one ht hz)
      + w ^ 2 * two_low_two ht hz
      + (1 + w) ^ 2 * mul_nonneg hl (sq_nonneg ((t ^ 2 + t) * z))

private theorem clockGap_nonneg {t C H : ℝ} (ht : 0 ≤ t) (hC : 1 ≤ C) (hH : 1 ≤ H) :
    0 ≤ clockGap t ((t ^ 2 + 4 * t + 1) * C ^ 2) ((t ^ 2 + 4 * t + 1) * H ^ 2)
      ((t ^ 2 + 4 * t + 1) * (C * H)) := by
  have hD : 0 ≤ t ^ 2 + 4 * t + 1 := by positivity
  rcases le_total H C with h | h
  · have hH0 : 0 < H := by linarith
    have h1 := clockGap_nonneg_of_le (S := (t ^ 2 + 4 * t + 1) * H ^ 2) (z := C / H - 1) ht
      (sub_nonneg.2 ((one_le_div hH0).2 h)) (le_mul_of_one_le_right hD (one_le_pow₀ hH))
    rw [add_sub_cancel] at h1
    have e1 : (t ^ 2 + 4 * t + 1) * H ^ 2 * (C / H) ^ 2 = (t ^ 2 + 4 * t + 1) * C ^ 2 := by
      field_simp
    have e2 : (t ^ 2 + 4 * t + 1) * H ^ 2 * (C / H) = (t ^ 2 + 4 * t + 1) * (C * H) := by
      field_simp
    rwa [e1, e2] at h1
  · have hC0 : 0 < C := by linarith
    have h1 := clockGap_nonneg_of_ge (S := (t ^ 2 + 4 * t + 1) * C ^ 2) (z := H / C - 1) ht
      (sub_nonneg.2 ((one_le_div hC0).2 h)) (le_mul_of_one_le_right hD (one_le_pow₀ hC))
    rw [add_sub_cancel] at h1
    have e1 : (t ^ 2 + 4 * t + 1) * C ^ 2 * (H / C) ^ 2 = (t ^ 2 + 4 * t + 1) * H ^ 2 := by
      field_simp
    have e2 : (t ^ 2 + 4 * t + 1) * C ^ 2 * (H / C) = (t ^ 2 + 4 * t + 1) * (C * H) := by
      field_simp
    rwa [e1, e2] at h1

/-- The difference of the two integrands as a quadratic polynomial in `s = dθ/dφ`. -/
noncomputable def clockForm (r τ H l C s : ℝ) : ℝ :=
  (C ^ 2 + τ * H ^ 2) ^ 2 * (C ^ 2 - 1) / C ^ 4 * s ^ 2 - (2 * C ^ 2 - 1 + r + l) * s
    + ((2 * C ^ 2 - 1 + r) * r * C ^ 2 / ((1 + r) * (C ^ 2 - 1)) + l
      - r * (C ^ 2 + τ * H ^ 2) ^ 2 / ((1 + r) * C ^ 2)
      + ((C - H) * (C + τ * H)) ^ 2 / ((1 + r) * C ^ 2))

/-- **The comparison.** For `0 < r ≤ 1` there is a number `τ > 0`, and for every `H ≥ 1` a
multiplier `l`, such that the quadratic polynomial in `s` is nonnegative for all `C > 1`. -/
theorem exists_clock_comparison {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ H : ℝ, 1 ≤ H → ∃ l : ℝ, ∀ C : ℝ, 1 < C → ∀ s : ℝ,
      0 ≤ clockForm r τ H l C s := by
  obtain ⟨t, ht, hD⟩ : ∃ t : ℝ, 0 ≤ t ∧ r * (t ^ 2 + 4 * t + 1) = 1 := by
    refine ⟨√(1 / r + 3) - 2, sub_nonneg.2 (Real.le_sqrt_of_sq_le ?_), ?_⟩
    · have := (one_le_div hr).2 hr1
      linarith
    · have h1 := Real.sq_sqrt (show 0 ≤ 1 / r + 3 by positivity)
      have h2 : r * (1 / r) = 1 := mul_one_div_cancel hr.ne'
      linear_combination r * h1 + h2
  refine ⟨1 + t, by linarith, fun H hH => ?_⟩
  set D := t ^ 2 + 4 * t + 1 with hD'
  have hD0 : 0 < D := by positivity
  have hrD : r = 1 / D := eq_one_div_of_mul_eq_one_left hD
  have hK : 0 < 4 * t ^ 2 + 9 * t + 3 := by positivity
  refine ⟨(D + 3) / D + (7 * t ^ 2 + 12 * t + 6) / (4 * t ^ 2 + 9 * t + 3)
    * (H ^ 2 - (D + 1) / D), fun C hC s => ?_⟩
  have hC0 : 0 < C := by linarith
  have hC1 : 0 < C ^ 2 - 1 := by nlinarith
  have hH0 : 0 < H := by linarith
  have hg := clockGap_nonneg ht hC.le hH
  unfold clockForm
  set l := (D + 3) / D + (7 * t ^ 2 + 12 * t + 6) / (4 * t ^ 2 + 9 * t + 3)
    * (H ^ 2 - (D + 1) / D) with hl
  set P := (C ^ 2 + (1 + t) * H ^ 2) ^ 2 * (C ^ 2 - 1) / C ^ 4 with hP
  have hP0 : 0 < P := by positivity
  set M := 2 * C ^ 2 - 1 + r + l with hM
  set R := (2 * C ^ 2 - 1 + r) * r * C ^ 2 / ((1 + r) * (C ^ 2 - 1)) + l
          - r * (C ^ 2 + (1 + t) * H ^ 2) ^ 2 / ((1 + r) * C ^ 2)
          + ((C - H) * (C + (1 + t) * H)) ^ 2 / ((1 + r) * C ^ 2) with hR
  have key : 4 * P * R - M ^ 2 = clockGap t (D * C ^ 2) (D * H ^ 2) (D * (C * H))
      / (D ^ 5 * (D + 1) * (4 * t ^ 2 + 9 * t + 3) ^ 2 * C ^ 6) := by
    rw [hP, hR, hM, hl, hrD, clockGap, ← hD']
    generalize 4 * t ^ 2 + 9 * t + 3 = K at *
    generalize 7 * t ^ 2 + 12 * t + 6 = n at *
    clear_value D
    field_simp
    ring
  have h1 : 0 ≤ 4 * P * R - M ^ 2 := by
    rw [key]
    positivity
  have h2 : 0 ≤ 4 * P * (P * s ^ 2 - M * s + R) := by
    linear_combination h1 + sq_nonneg (2 * P * s - M)
  exact nonneg_of_mul_nonneg_right h2 (by positivity)

end PhysicsMath.Mathematics
