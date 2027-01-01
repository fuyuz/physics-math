module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic.ComputeDegree
public import PhysicsMath.Mathematics.QuadraticRoots

/-!
# The criterion of Routh and Hurwitz for a quartic

All complex roots of `λ⁴ + a₃λ³ + a₂λ² + a₁λ + a₀` with real coefficients have a negative real
part exactly if `a₃, a₁, a₀ > 0` and `a₁² + a₃²a₀ < a₃a₂a₁`. The proof factors the quartic into
two real quadratics. Pure algebra; no physical assumption is used.

## Main results
- `exists_quadratic_factors_of_quartic`: a real quartic is a product of two real quadratics
- `forall_re_neg_of_quartic_iff`

## References
- A. Hurwitz, *Ueber die Bedingungen, unter welchen eine Gleichung nur Wurzeln mit negativen reellen
  Theilen besitzt*, Math. Ann. 46, 273 (1895)
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Complex Polynomial

/-- A quartic with a root that is not real has the real quadratic factor of that root. -/
private theorem factors_of_nonreal_root {a₃ a₂ a₁ a₀ : ℝ} {r : ℂ} (hr : r.im ≠ 0)
    (h : r ^ 4 + a₃ * r ^ 3 + a₂ * r ^ 2 + a₁ * r + a₀ = 0) :
    ∃ p₁ q₁ p₂ q₂ : ℝ, a₃ = p₁ + p₂ ∧ a₂ = q₁ + q₂ + p₁ * p₂ ∧ a₁ = p₁ * q₂ + p₂ * q₁
      ∧ a₀ = q₁ * q₂ := by
  set p : ℝ := -(2 * r.re) with hp
  set q : ℝ := r.re ^ 2 + r.im ^ 2 with hq
  set b : ℝ := a₃ - p with hb
  set c : ℝ := a₂ - q - p * b with hc
  set α : ℝ := a₁ - q * b - p * c with hα
  set β : ℝ := a₀ - q * c with hβ
  have hquad : r ^ 2 + p * r + q = 0 := by
    apply Complex.ext
    · simp only [sq, add_re, mul_re, ofReal_re, ofReal_im, zero_re, zero_mul, sub_zero, hp, hq]
      ring
    · simp only [sq, add_im, mul_im, ofReal_re, ofReal_im, zero_im, zero_mul, add_zero, hp]
      ring
  have e : (α : ℂ) * r + β = 0 := by
    have e3 : (a₃ : ℂ) = p + b := by
      rw [hb]
      push_cast
      ring
    have e2 : (a₂ : ℂ) = c + q + p * b := by
      rw [hc]
      push_cast
      ring
    have e1 : (a₁ : ℂ) = α + q * b + p * c := by
      rw [hα]
      push_cast
      ring
    have e0 : (a₀ : ℂ) = β + q * c := by
      rw [hβ]
      push_cast
      ring
    rw [e3, e2, e1, e0] at h
    linear_combination h - (r ^ 2 + b * r + c) * hquad
  have hα0 : α = 0 := by
    have := congrArg im e
    simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, zero_im] at this
    exact (mul_eq_zero.1 this).resolve_right hr
  have hβ0 : β = 0 := by
    rw [hα0, ofReal_zero, zero_mul, zero_add] at e
    exact_mod_cast e
  refine ⟨p, q, b, c, by rw [hb]; ring, by rw [hc]; ring, ?_, ?_⟩
  · linear_combination hα0 - hα
  · linear_combination hβ0 - hβ

/-- **A real quartic is a product of two real quadratics**,
`(λ² + p₁λ + q₁)(λ² + p₂λ + q₂)`. -/
theorem exists_quadratic_factors_of_quartic (a₃ a₂ a₁ a₀ : ℝ) :
    ∃ p₁ q₁ p₂ q₂ : ℝ, a₃ = p₁ + p₂ ∧ a₂ = q₁ + q₂ + p₁ * p₂ ∧ a₁ = p₁ * q₂ + p₂ * q₁
      ∧ a₀ = q₁ * q₂ := by
  obtain ⟨r, hr⟩ : ∃ r : ℂ, r ^ 4 + a₃ * r ^ 3 + a₂ * r ^ 2 + a₁ * r + a₀ = 0 := by
    have hd : (X ^ 4 + C (a₃ : ℂ) * X ^ 3 + C (a₂ : ℂ) * X ^ 2 + C (a₁ : ℂ) * X
        + C (a₀ : ℂ)).degree = 4 := by compute_degree!
    obtain ⟨r, hr⟩ := Complex.exists_root (by rw [hd]; exact Nat.cast_pos.2 four_pos)
    exact ⟨r, by simpa [IsRoot] using hr⟩
  by_cases him : r.im = 0
  swap
  · exact factors_of_nonreal_root him hr
  obtain ⟨x, rfl⟩ : ∃ x : ℝ, r = x := ⟨r.re, by
    apply Complex.ext <;> simp [him]⟩
  have hx : x ^ 4 + a₃ * x ^ 3 + a₂ * x ^ 2 + a₁ * x + a₀ = 0 := by exact_mod_cast hr
  -- the cubic that remains
  set c₂ := a₃ + x with hc₂
  set c₁ := a₂ + x * c₂ with hc₁
  set c₀ := a₁ + x * c₁ with hc₀
  have h0 : a₀ = -(x * c₀) := by
    rw [hc₀, hc₁, hc₂]
    linear_combination hx
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 3 + c₂ * s ^ 2 + c₁ * s + c₀ = 0 := by
    have hd : (X ^ 3 + C (c₂ : ℂ) * X ^ 2 + C (c₁ : ℂ) * X + C (c₀ : ℂ)).degree = 3 := by
      compute_degree!
    obtain ⟨s, hs⟩ := Complex.exists_root (by rw [hd]; exact Nat.cast_pos.2 three_pos)
    exact ⟨s, by simpa [IsRoot] using hs⟩
  by_cases hsim : s.im = 0
  swap
  · refine factors_of_nonreal_root hsim ?_
    have e2 : (c₂ : ℂ) = a₃ + x := by
      rw [hc₂]
      push_cast
      ring
    have e1 : (c₁ : ℂ) = a₂ + x * c₂ := by
      rw [hc₁]
      push_cast
      ring
    have e0 : (c₀ : ℂ) = a₁ + x * c₁ := by
      rw [hc₀]
      push_cast
      ring
    have e : (a₀ : ℂ) = -(x * c₀) := by exact_mod_cast h0
    rw [e, e0, e1, e2]
    rw [e0, e1, e2] at hs
    linear_combination (s - x) * hs
  obtain ⟨y, rfl⟩ : ∃ y : ℝ, s = y := ⟨s.re, by
    apply Complex.ext <;> simp [hsim]⟩
  have hy : y ^ 3 + c₂ * y ^ 2 + c₁ * y + c₀ = 0 := by exact_mod_cast hs
  set d₁ := c₂ + y with hd₁
  set d₀ := c₁ + y * d₁ with hd₀
  have hc : c₀ = -(y * d₀) := by
    rw [hd₀, hd₁]
    linear_combination hy
  refine ⟨-(x + y), x * y, d₁, d₀, ?_, ?_, ?_, ?_⟩
  · rw [hd₁, hc₂]
    ring
  · rw [hd₀, hc₁]
    linear_combination (-x) * hd₁
  · have : a₁ = c₀ - x * c₁ := by rw [hc₀]; ring
    rw [this, hc]
    linear_combination x * hd₀
  · rw [h0, hc]
    ring

/-- All roots of `z² + p z + q` have a negative real part iff `p, q > 0`. -/
private theorem forall_re_neg_iff_pos (p q : ℝ) :
    (∀ z : ℂ, z ^ 2 + p * z + q = 0 → z.re < 0) ↔ 0 < p ∧ 0 < q := by
  have h := forall_root_re_neg_iff (τ := -p) (δ := q)
  simp only [ofReal_neg, neg_mul, sub_neg_eq_add, neg_lt_zero] at h
  exact h

/-- **Routh–Hurwitz criterion for a quartic.** -/
theorem forall_re_neg_of_quartic_iff (a₃ a₂ a₁ a₀ : ℝ) :
    (∀ z : ℂ, z ^ 4 + a₃ * z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀ = 0 → z.re < 0)
      ↔ 0 < a₃ ∧ 0 < a₁ ∧ 0 < a₀ ∧ a₁ ^ 2 + a₃ ^ 2 * a₀ < a₃ * a₂ * a₁ := by
  obtain ⟨p₁, q₁, p₂, q₂, h3, h2, h1, h0⟩ := exists_quadratic_factors_of_quartic a₃ a₂ a₁ a₀
  have hfac : ∀ z : ℂ, z ^ 4 + a₃ * z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀
      = (z ^ 2 + p₁ * z + q₁) * (z ^ 2 + p₂ * z + q₂) := fun z => by
    rw [h3, h2, h1, h0]
    push_cast
    ring
  have hroots : (∀ z : ℂ, z ^ 4 + a₃ * z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀ = 0 → z.re < 0)
      ↔ (0 < p₁ ∧ 0 < q₁) ∧ 0 < p₂ ∧ 0 < q₂ := by
    simp only [hfac, mul_eq_zero, or_imp, forall_and, forall_re_neg_iff_pos]
  have hdet : a₃ * a₂ * a₁ - (a₁ ^ 2 + a₃ ^ 2 * a₀)
      = p₁ * p₂ * ((q₁ - q₂) ^ 2 + a₃ * a₁) := by
    rw [h3, h2, h1, h0]
    ring
  rw [hroots]
  constructor
  · rintro ⟨⟨hp1, hq1⟩, hp2, hq2⟩
    have h3' : 0 < a₃ := by rw [h3]; positivity
    have h1' : 0 < a₁ := by rw [h1]; positivity
    refine ⟨h3', h1', by rw [h0]; positivity, ?_⟩
    rw [← sub_pos, hdet]
    positivity
  · rintro ⟨h3', h1', h0', hd⟩
    have hbr : 0 < (q₁ - q₂) ^ 2 + a₃ * a₁ := by positivity
    have hpp : 0 < p₁ * p₂ := by
      rw [← sub_pos, hdet] at hd
      exact pos_of_mul_pos_left hd hbr.le
    have hsum : 0 < p₁ + p₂ := h3 ▸ h3'
    have hp1 : 0 < p₁ := by
      by_contra hc
      rw [not_lt] at hc
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hc (by linarith : (0 : ℝ) ≤ p₂)]
    have hp2 : 0 < p₂ := pos_of_mul_pos_right hpp hp1.le
    have hqq : 0 < q₁ * q₂ := h0 ▸ h0'
    have hq1 : 0 < q₁ := by
      by_contra hc
      rw [not_lt] at hc
      have hq2 : q₂ ≤ 0 := by
        by_contra hq2
        rw [not_le] at hq2
        linarith [mul_nonpos_of_nonpos_of_nonneg hc hq2.le]
      have e1 := mul_nonpos_of_nonneg_of_nonpos hp1.le hq2
      have e2 := mul_nonpos_of_nonneg_of_nonpos hp2.le hc
      linarith
    exact ⟨⟨hp1, hq1⟩, hp2, pos_of_mul_pos_right hqq hq1.le⟩

end PhysicsMath.Mathematics
