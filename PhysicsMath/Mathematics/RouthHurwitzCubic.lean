module

public import PhysicsMath.Mathematics.QuadraticRoots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The criterion of Routh and Hurwitz for a cubic

For `a₂, a₁, a₀ > 0` all complex roots of `λ³ + a₂ λ² + a₁ λ + a₀` have a negative real part
exactly if `a₀ < a₂ a₁`. Pure mathematics; no physical assumption is used.

## Main results
- `forall_re_neg_of_cubic_iff`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Complex

/-- All roots of `z² + p z + q` with `q > 0` have a negative real part iff `p > 0`. -/
theorem forall_re_neg_of_quadratic_iff {p q : ℝ} (hq : 0 < q) :
    (∀ z : ℂ, z ^ 2 + p * z + q = 0 → z.re < 0) ↔ 0 < p := by
  have h := forall_root_re_neg_iff (τ := -p) (δ := q)
  simp only [ofReal_neg, neg_mul, sub_neg_eq_add, neg_lt_zero] at h
  exact h.trans (and_iff_left hq)

/-- **Routh–Hurwitz criterion for a cubic** with positive coefficients. -/
theorem forall_re_neg_of_cubic_iff {a₂ a₁ a₀ : ℝ} (h2 : 0 < a₂) (h1 : 0 < a₁) (h0 : 0 < a₀) :
    (∀ z : ℂ, z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀ = 0 → z.re < 0) ↔ a₀ < a₂ * a₁ := by
  -- a negative real root
  obtain ⟨t, ht, hroot⟩ : ∃ t : ℝ, t < 0 ∧ t ^ 3 + a₂ * t ^ 2 + a₁ * t + a₀ = 0 := by
    set f : ℝ → ℝ := fun t => t ^ 3 + a₂ * t ^ 2 + a₁ * t + a₀ with hf
    set M := a₂ + a₀ / a₁ + 1 with hM
    have hM1 : 1 ≤ M := by
      have : 0 ≤ a₀ / a₁ := (div_pos h0 h1).le
      linarith
    have hfM : f (-M) ≤ 0 := by
      have hcancel : a₁ * (a₀ / a₁) = a₀ := mul_div_cancel₀ _ h1.ne'
      have h3 : a₀ ≤ a₁ * M := by
        have : a₁ * (a₀ / a₁) ≤ a₁ * M := mul_le_mul_of_nonneg_left (by linarith) h1.le
        linarith
      have h4 : a₂ - M ≤ 0 := by
        have : 0 ≤ a₀ / a₁ := (div_pos h0 h1).le
        linarith
      have h5 : M ^ 2 * (a₂ - M) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg M) h4
      have e : f (-M) = M ^ 2 * (a₂ - M) + (a₀ - a₁ * M) := by
        simp only [hf]
        ring
      linarith
    have hf0 : 0 < f 0 := by simpa [hf] using h0
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc (by linarith : -M ≤ 0)
      (by fun_prop : Continuous f).continuousOn ⟨hfM, hf0.le⟩
    refine ⟨t, lt_of_le_of_ne ht.2 fun h => ?_, hft⟩
    rw [h] at hft
    exact hf0.ne' hft
  -- factorization
  set p := a₂ + t with hp
  set q := a₁ + t * p with hq
  have ha0 : a₀ = -t * q := by
    rw [hq, hp]
    linear_combination hroot
  have hq0 : 0 < q := by
    by_contra h
    exact h0.not_ge (ha0 ▸ mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.1 h))
  have hfac : ∀ z : ℂ, z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀ = (z - t) * (z ^ 2 + p * z + q) := by
    intro z
    have e2 : (a₂ : ℂ) = p - t := by
      rw [hp]
      push_cast
      ring
    have e1 : (a₁ : ℂ) = q - t * p := by
      rw [hq]
      push_cast
      ring
    have e0 : (a₀ : ℂ) = -t * q := by exact_mod_cast ha0
    rw [e2, e1, e0]
    ring
  have hsign : a₂ * a₁ - a₀ = p * (a₁ + t ^ 2) := by
    rw [ha0, hq, hp]
    ring
  have hpos : 0 < a₁ + t ^ 2 := by positivity
  have hiff : 0 < p ↔ a₀ < a₂ * a₁ := by
    rw [← sub_pos (a := a₂ * a₁), hsign, mul_pos_iff_of_pos_right hpos]
  rw [← hiff, ← forall_re_neg_of_quadratic_iff hq0]
  constructor
  · intro h z hz
    exact h z (by rw [hfac, hz, mul_zero])
  · intro h z hz
    rw [hfac] at hz
    rcases mul_eq_zero.1 hz with h3 | h3
    · rw [sub_eq_zero.1 h3, ofReal_re]
      exact ht
    · exact h z h3

end PhysicsMath.Mathematics
