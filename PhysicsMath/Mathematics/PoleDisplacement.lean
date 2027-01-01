module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Positivity

/-!
# The displacement of a zero to the second order

If the gap of a band polynomial (`BandPolynomial.lean`) at the critical point `ξ` is opened by a
small amount `ε`, a complex zero `μ` of `p - c` moves by `ε m + ε² w` with `m = μ²/(μ - ξ)`. This
file has the algebra of the critical case in which `Re (u m) = 0`, so that the linear functional
`Re (u μ)` does not change to the first order. If `ξ` is the last critical point, the change to the
second order is negative: a stationary point of `Re (u μ)` along such a path is a maximum.

Pure mathematics; no physical assumption is used.

## Main results
- `im_mul_neg_of_re_eq_zero`: the direction of the first-order displacement
- `second_order_eq`: the second-order displacement in partial fractions
- `re_second_order_neg`: **`Re (u w) < 0`**
-/

@[expose] public section

open Complex Finset
open scoped ComplexConjugate

namespace PhysicsMath.Mathematics

/-- `Im ((μ + g)/(μ - ξ)) = -(ξ + g) Im μ / |μ - ξ|²`. -/
theorem im_add_div_sub (μ : ℂ) (g ξ : ℝ) :
    ((μ + g) / (μ - ξ)).im = -((ξ + g) * μ.im / normSq (μ - ξ)) := by
  rw [div_im]
  simp only [add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im, add_zero, sub_zero]
  ring

/-- **The direction of a displacement without a first-order effect.** If the displacement
`m = μ²/(μ - ξ)` does not change `Re (u μ) > 0` to the first order, then `Im (u m) < 0`, and `ξ`
lies beyond `μ`. -/
theorem im_mul_neg_of_re_eq_zero {u μ : ℂ} {ξ : ℝ} (hμ : 0 < μ.im) (hu : 0 < u.re)
    (hu' : 0 ≤ u.im) (hG : 0 < (u * μ).re) (h0 : (u * (μ ^ 2 / (μ - ξ))).re = 0) (hξ : 0 < ξ) :
    (u * (μ ^ 2 / (μ - ξ))).im < 0 ∧ (u * (μ - ξ)).re < 0 := by
  have hD : 0 < normSq (μ - ξ) := normSq_pos.2 fun h => by
    have := congrArg im h
    simp only [sub_im, ofReal_im, sub_zero, zero_im] at this
    exact hμ.ne' this
  have e : u * (μ ^ 2 / (μ - ξ)) = (u * μ ^ 2 * conj (μ - ξ)) / (normSq (μ - ξ) : ℂ) := by
    rw [← mul_div_assoc, normSq_eq_conj_mul_self, mul_comm _ (μ - ξ), mul_div_mul_right]
    exact (map_ne_zero _).2 (normSq_pos.1 hD)
  rw [e, div_ofReal_re, div_eq_zero_iff, or_iff_left hD.ne'] at h0
  rw [e, div_ofReal_im]
  have hx : 0 < μ.re := by
    rw [mul_re] at hG
    have := mul_nonneg hu' hμ.le
    exact pos_of_mul_pos_right (by linarith) hu.le
  have hb : 0 < (u * μ).im := by
    rw [mul_im]
    have := mul_pos hu hμ
    have := mul_nonneg hu' hx.le
    linarith
  set a := (u * μ).re
  set b := (u * μ).im
  have hn : 0 < μ.re ^ 2 + μ.im ^ 2 := by positivity
  have e1 : (u * μ ^ 2 * conj (μ - ξ)).re
      = (μ.re ^ 2 + μ.im ^ 2) * a - ξ * (a * μ.re - b * μ.im) := by
    simp only [a, b, pow_two, mul_re, mul_im, sub_re, sub_im, conj_re, conj_im, ofReal_re,
      ofReal_im]
    ring
  have e2 : (u * μ ^ 2 * conj (μ - ξ)).im
      = (μ.re ^ 2 + μ.im ^ 2) * b - ξ * (a * μ.im + b * μ.re) := by
    simp only [a, b, pow_two, mul_re, mul_im, sub_re, sub_im, conj_re, conj_im, ofReal_re,
      ofReal_im]
    ring
  rw [e1] at h0
  have h1 : 0 < a * μ.re - b * μ.im := by
    refine pos_of_mul_pos_right (a := ξ) ?_ hξ.le
    have := mul_pos hn hG
    linarith
  constructor
  · refine div_neg_of_neg_of_pos ?_ hD
    rw [e2]
    refine neg_of_mul_neg_right (a := a * μ.re - b * μ.im) ?_ h1.le
    have : 0 < (μ.re ^ 2 + μ.im ^ 2) * μ.im * (a ^ 2 + b ^ 2) := by positivity
    linear_combination this + (a * μ.im + b * μ.re) * h0
  · have e3 : (μ.re ^ 2 + μ.im ^ 2) * (u * (μ - ξ)).re
        = (μ.re ^ 2 + μ.im ^ 2) * a - ξ * (a * μ.re + b * μ.im) := by
      simp only [a, b, mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im]
      ring
    refine neg_of_mul_neg_right (a := μ.re ^ 2 + μ.im ^ 2) ?_ hn.le
    rw [e3]
    have := mul_pos hξ (mul_pos hb hμ)
    linarith

/-- If the displacement for `ξ` does not change `Re (u μ) > 0` to the first order, and the one for
`x` does not decrease it, then `x ≤ ξ`. -/
theorem le_of_re_nonneg {u μ : ℂ} {ξ x : ℝ} (hμ : μ.im ≠ 0) (hG : 0 < (u * μ).re) (hξ : 0 < ξ)
    (h0 : (u * (μ ^ 2 / (μ - ξ))).re = 0) (h1 : 0 ≤ (u * (μ ^ 2 / (μ - x))).re) : x ≤ ξ := by
  have key : ∀ t : ℝ, 0 < normSq (μ - t) ∧ (u * (μ ^ 2 / (μ - t))).re
      = (normSq μ * (u * μ).re - t * (u * μ ^ 2).re) / normSq (μ - t) := fun t => by
    have hD : μ - t ≠ 0 := fun h => hμ (by simpa using congrArg im h)
    refine ⟨normSq_pos.2 hD, ?_⟩
    have e : u * (μ ^ 2 / (μ - t))
        = ((normSq μ : ℝ) * (u * μ) - (t : ℝ) * (u * μ ^ 2)) / (normSq (μ - t) : ℝ) := by
      rw [normSq_eq_conj_mul_self, normSq_eq_conj_mul_self, map_sub, conj_ofReal]
      have h2 : conj μ - t ≠ 0 := by
        rw [← conj_ofReal, ← map_sub]
        exact (map_ne_zero _).2 hD
      field_simp
    rw [e, div_ofReal_re, sub_re, re_ofReal_mul, re_ofReal_mul]
  obtain ⟨h2, h3⟩ := key ξ
  obtain ⟨h4, h5⟩ := key x
  rw [h3, div_eq_zero_iff, or_iff_left h2.ne'] at h0
  rw [h5, le_div_iff₀ h4, zero_mul] at h1
  have h6 : 0 < normSq μ * (u * μ).re :=
    mul_pos (normSq_pos.2 fun h => hμ (by rw [h, zero_im])) hG
  have h7 : 0 < (u * μ ^ 2).re := pos_of_mul_pos_right (by linarith) hξ.le
  exact le_of_mul_le_mul_right (by linarith) h7

/-- The part of the second-order displacement that does not depend on the other critical points. -/
theorem re_mul_sq_mul_neg {u m μ : ℂ} {ξ : ℝ} (h0 : (u * m).re = 0) (hσ : (u * m).im ≠ 0)
    (h1 : 0 < (u * μ).re) (h2 : (u * (μ - ξ)).re < 0) :
    (u * (m ^ 2 * (2 / μ - 1 / (μ - ξ) / 2))).re < 0 := by
  have hu : u ≠ 0 := by rintro rfl; simp at hσ
  have hμ : μ ≠ 0 := by rintro rfl; simp at h1
  have hμ' : μ - ξ ≠ 0 := fun h => by simp [h] at h2
  have e : u * m = ((u * m).im : ℂ) * I := by
    apply Complex.ext <;> simp [h0]
  have e1 : u * (m ^ 2 * (2 / μ - 1 / (μ - ξ) / 2))
      = ((-(u * m).im ^ 2 : ℝ) : ℂ) * (((2 : ℝ) : ℂ) * (u * μ)⁻¹
        - ((1 / 2 : ℝ) : ℂ) * (u * (μ - ξ))⁻¹) := by
    have e2 : u * (m ^ 2 * (2 / μ - 1 / (μ - ξ) / 2))
      = (u * m) ^ 2 * (2 * (u * μ)⁻¹ - 1 / 2 * (u * (μ - ξ))⁻¹) := by
      field_simp
    rw [e2, e, mul_pow, I_sq]
    simp
  rw [e1, re_ofReal_mul, sub_re, re_ofReal_mul, re_ofReal_mul, inv_re, inv_re]
  have h3 : 0 < (u * μ).re / normSq (u * μ) := div_pos h1 (normSq_pos.2 (mul_ne_zero hu hμ))
  have h4 : (u * (μ - ξ)).re / normSq (u * (μ - ξ)) < 0 :=
    div_neg_of_neg_of_pos h2 (normSq_pos.2 (mul_ne_zero hu hμ'))
  have h5 : 0 < (u * m).im ^ 2 := by positivity
  nlinarith

/-- The part of the second-order displacement that belongs to another critical point `x < ξ`. -/
theorem re_mul_le_zero {u m μ : ℂ} {ξ x δ : ℝ} (hμ : 0 < μ.im) (hx : 0 < x) (hxξ : x < ξ)
    (h0 : (u * m).re = 0) (hσ : (u * m).im < 0)
    (hδ : δ * (2 * normSq (μ - ξ)) = ξ * μ.im ^ 2) :
    (u * (m * ((μ + (ξ * x / (ξ - x) : ℝ)) / (μ - ξ) / 2 - δ / (μ - x)))).re ≤ 0 := by
  have hpos : ∀ t : ℝ, μ.im ^ 2 ≤ normSq (μ - t) := fun t => by
    rw [normSq_apply, sub_im, ofReal_im, sub_zero]
    nlinarith [mul_self_nonneg (μ - t).re]
  have hy : 0 < μ.im ^ 2 := by positivity
  have hD := hy.trans_le (hpos ξ)
  have hg : 0 < ξ * x / (ξ - x) := div_pos (mul_pos (hx.trans hxξ) hx) (sub_pos.2 hxξ)
  set g := ξ * x / (ξ - x)
  have hδ0 : 0 < δ := by
    have := mul_pos (hx.trans hxξ) hy
    rw [← hδ] at this
    exact pos_of_mul_pos_left this (by positivity)
  have e1 : ((1 : ℂ) / (μ - x)).im = -(μ.im / normSq (μ - x)) := by
    rw [one_div, inv_im]
    simp [neg_div]
  have e2 : ((μ + (g : ℝ)) / (μ - ξ) / 2 - δ / (μ - x)).im
      = -((ξ + g) * μ.im / normSq (μ - ξ)) / 2 + δ * (μ.im / normSq (μ - x)) := by
    have : (μ + (g : ℝ)) / (μ - ξ) / 2 - δ / (μ - x)
        = ((1 / 2 : ℝ) : ℂ) * ((μ + (g : ℝ)) / (μ - ξ)) - (δ : ℂ) * (1 / (μ - x)) := by
      push_cast
      ring
    rw [this, sub_im, im_ofReal_mul, im_ofReal_mul, e1, im_add_div_sub]
    ring
  have h3 : ((μ + (g : ℝ)) / (μ - ξ) / 2 - δ / (μ - x)).im ≤ 0 := by
    rw [e2]
    have h4 : δ * (μ.im / normSq (μ - x)) ≤ δ * (μ.im / μ.im ^ 2) := by
      gcongr
      exact hpos x
    have h5 : δ * (μ.im / μ.im ^ 2) = ξ * μ.im / normSq (μ - ξ) / 2 := by
      field_simp
      linear_combination hδ
    have h6 : 0 < g * μ.im / normSq (μ - ξ) := by positivity
    have h7 : (ξ + g) * μ.im / normSq (μ - ξ)
      = ξ * μ.im / normSq (μ - ξ) + g * μ.im / normSq (μ - ξ) := by ring
    linarith
  rw [← mul_assoc, mul_re, h0, zero_mul, zero_sub]
  nlinarith

/-- **The second-order displacement in partial fractions.** The left side comes from the Taylor
expansion, with the corrections `δ - x i² / (2 (ξ - x i))` at the other critical points `x i`. -/
theorem second_order_eq {ι : Type*} (s : Finset ι) (x : ι → ℝ) {μ m : ℂ} {ξ δ : ℝ}
    (hμ : 0 < μ.im) (hm : m * (μ - ξ) = μ ^ 2) (hx : ∀ i ∈ s, x i ≠ ξ) :
    (2 * m ^ 2 / μ + (∑ i ∈ s, 1 / (μ - x i)) * m ^ 2 / 2 - m ^ 2 / (μ - ξ) / 2
      - m * ∑ i ∈ s, (δ - x i ^ 2 / (2 * (ξ - x i)) : ℝ) / (μ - x i))
    = m ^ 2 * (2 / μ - 1 / (μ - ξ) / 2)
      + ∑ i ∈ s, m * ((μ + (ξ * x i / (ξ - x i) : ℝ)) / (μ - ξ) / 2 - δ / (μ - x i)) := by
  have hne : ∀ t : ℝ, μ - t ≠ 0 := fun t h => by
    have := congrArg im h
    simp only [sub_im, ofReal_im, sub_zero, zero_im] at this
    exact hμ.ne' this
  have hm' : m = μ ^ 2 / (μ - ξ) := by rw [eq_div_iff (hne ξ), hm]
  have key : ∑ i ∈ s, m * ((μ + (ξ * x i / (ξ - x i) : ℝ)) / (μ - ξ) / 2 - δ / (μ - x i))
      = ∑ i ∈ s, (1 / (μ - x i) * m ^ 2 / 2
        - m * ((δ - x i ^ 2 / (2 * (ξ - x i)) : ℝ) / (μ - x i))) := by
    refine sum_congr rfl fun i hi => ?_
    have h1 := hne ξ
    have h2 := hne (x i)
    have h3 : (ξ : ℂ) - x i ≠ 0 := by
      rw [← ofReal_sub]
      exact ofReal_ne_zero.2 (sub_ne_zero.2 (hx i hi).symm)
    rw [hm']
    push_cast
    field_simp
    ring
  rw [key, sum_sub_distrib, ← mul_sum, sum_mul, sum_div]
  ring

/-- **The change to the second order is negative** if all other critical points `x i` lie between
`0` and `ξ`. -/
theorem re_second_order_neg {ι : Type*} (s : Finset ι) (x : ι → ℝ) {u μ : ℂ} {ξ δ : ℝ}
    (hμ : 0 < μ.im) (hu : 0 < u.re) (hu' : 0 ≤ u.im) (hG : 0 < (u * μ).re) (hξ : 0 < ξ)
    (h0 : (u * (μ ^ 2 / (μ - ξ))).re = 0) (hx : ∀ i ∈ s, 0 < x i ∧ x i < ξ)
    (hδ : δ * (2 * normSq (μ - ξ)) = ξ * μ.im ^ 2) {m w : ℂ} (hm : m = μ ^ 2 / (μ - ξ))
    (hw : w = 2 * m ^ 2 / μ + (∑ i ∈ s, 1 / (μ - x i)) * m ^ 2 / 2 - m ^ 2 / (μ - ξ) / 2
      - m * ∑ i ∈ s, (δ - x i ^ 2 / (2 * (ξ - x i)) : ℝ) / (μ - x i)) : (u * w).re < 0 := by
  obtain ⟨h1, h2⟩ := im_mul_neg_of_re_eq_zero hμ hu hu' hG h0 hξ
  rw [← hm] at h0 h1
  have h3 : m * (μ - ξ) = μ ^ 2 := by
    rw [hm, div_mul_cancel₀]
    rintro h
    simp [h] at h2
  rw [hw, second_order_eq s x hμ h3 fun i hi => (hx i hi).2.ne, mul_add, add_re, mul_sum, re_sum]
  exact add_neg_of_neg_of_nonpos (re_mul_sq_mul_neg h0 h1.ne hG h2)
    (sum_nonpos fun i hi => re_mul_le_zero hμ (hx i hi).1 (hx i hi).2 h0 h1 hδ)

end PhysicsMath.Mathematics
