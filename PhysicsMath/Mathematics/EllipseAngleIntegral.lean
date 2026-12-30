module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# `∫₀^{2π} dθ/(a cos²θ + b sin²θ) = 2π/√(ab)`

Pure analysis; no physical assumption is used.

## Main results
- `integral_inv_add_mul_cos_sin_sq`
-/

@[expose] public section

open Real MeasureTheory

namespace PhysicsMath.Mathematics

/-- **The angle integral of an ellipse**: `∫₀^{2π} dθ/(a cos²θ + b sin²θ) = 2π/√(ab)`. -/
theorem integral_inv_add_mul_cos_sin_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ θ in (0 : ℝ)..2 * π, (a * cos θ ^ 2 + b * sin θ ^ 2)⁻¹ = 2 * π / √(a * b) := by
  set c := √(b / a) with hc
  have c0 : 0 < c := sqrt_pos.2 (div_pos hb ha)
  have hb' : b = a * c ^ 2 := by
    rw [hc, sq_sqrt (div_pos hb ha).le]
    field_simp
  have root : √(a * b) = a * c := by
    have e : a * b = (a * c) ^ 2 := by
      rw [hb']
      ring
    rw [e, sqrt_sq (mul_pos ha c0).le]
  have den : ∀ θ : ℝ, 0 < cos θ ^ 2 + c * sin θ ^ 2 := by
    intro θ
    rcases eq_or_ne (cos θ) 0 with h | h
    · have s : sin θ ^ 2 = 1 := by
        rw [sin_sq, h]
        ring
      rw [h, s]
      linarith
    · have := mul_nonneg c0.le (sq_nonneg (sin θ))
      have := pow_two_pos_of_ne_zero h
      linarith
  -- a continuous branch of `arctan (c tan θ)`
  set F : ℝ → ℝ := fun θ =>
    (θ + arctan ((c - 1) * (sin θ * cos θ) / (cos θ ^ 2 + c * sin θ ^ 2))) / (a * c) with hF
  have d : ∀ θ, HasDerivAt F (a * cos θ ^ 2 + b * sin θ ^ 2)⁻¹ θ := by
    intro θ
    have num := ((hasDerivAt_sin θ).mul (hasDerivAt_cos θ)).const_mul (c - 1)
    have dd := ((hasDerivAt_cos θ).pow 2).add (((hasDerivAt_sin θ).pow 2).const_mul c)
    have q := num.div dd (den θ).ne'
    have h := ((hasDerivAt_id θ).add q.arctan).div_const (a * c)
    refine h.congr_deriv ?_
    have p : a * cos θ ^ 2 + b * sin θ ^ 2 ≠ 0 := by
      have h1 : 0 < cos θ ^ 2 + c ^ 2 * sin θ ^ 2 := by
        rcases eq_or_ne (cos θ) 0 with h | h
        · have s : sin θ ^ 2 = 1 := by
            rw [sin_sq, h]
            ring
          rw [h, s]
          have := pow_pos c0 2
          linarith
        · have := mul_nonneg (sq_nonneg c) (sq_nonneg (sin θ))
          have := pow_two_pos_of_ne_zero h
          linarith
      have e : a * cos θ ^ 2 + b * sin θ ^ 2 = a * (cos θ ^ 2 + c ^ 2 * sin θ ^ 2) := by
        rw [hb']
        ring
      rw [e]
      exact (mul_pos ha h1).ne'
    have h0 := (den θ).ne'
    have one : sin θ ^ 2 = 1 - cos θ ^ 2 := sin_sq θ
    have big : (cos θ ^ 2 + c * sin θ ^ 2) ^ 2 + ((c - 1) * (sin θ * cos θ)) ^ 2
        = cos θ ^ 2 + c ^ 2 * sin θ ^ 2 := by
      linear_combination (cos θ ^ 2 + c ^ 2 * sin θ ^ 2) * sin_sq_add_cos_sq θ
    have p' : a * cos θ ^ 2 + b * sin θ ^ 2 = a * (cos θ ^ 2 + c ^ 2 * sin θ ^ 2) := by
      rw [hb']
      ring
    have h1 : cos θ ^ 2 + c ^ 2 * sin θ ^ 2 ≠ 0 := fun h => p (by rw [p', h, mul_zero])
    have sq : 1 + ((c - 1) * (sin θ * cos θ) / (cos θ ^ 2 + c * sin θ ^ 2)) ^ 2
        = (cos θ ^ 2 + c ^ 2 * sin θ ^ 2) / (cos θ ^ 2 + c * sin θ ^ 2) ^ 2 := by
      rw [div_pow, ← big]
      field_simp
    have top : (c - 1) * (cos θ * cos θ + sin θ * -sin θ) * (cos θ ^ 2 + c * sin θ ^ 2)
          - (c - 1) * (sin θ * cos θ)
            * ((2 : ℕ) * cos θ ^ (2 - 1) * -sin θ + c * ((2 : ℕ) * sin θ ^ (2 - 1) * cos θ))
        = c - (cos θ ^ 2 + c ^ 2 * sin θ ^ 2) := by
      push_cast
      linear_combination ((c - 1) * (cos θ ^ 2 - c * sin θ ^ 2) + c) * sin_sq_add_cos_sq θ
    simp only [Pi.div_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
    rw [top, sq, p']
    have := ha.ne'
    have := c0.ne'
    field_simp
    ring
  have cont : Continuous fun θ => (a * cos θ ^ 2 + b * sin θ ^ 2)⁻¹ := by
    refine Continuous.inv₀ (by fun_prop) fun θ => ?_
    rcases eq_or_ne (cos θ) 0 with h | h
    · have s : sin θ ^ 2 = 1 := by
        rw [sin_sq, h]
        ring
      rw [h, s]
      simpa using hb.ne'
    · have := mul_nonneg hb.le (sq_nonneg (sin θ))
      have := mul_pos ha (pow_two_pos_of_ne_zero h)
      exact (by linarith : 0 < a * cos θ ^ 2 + b * sin θ ^ 2).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => d θ)
    (cont.intervalIntegrable _ _), root]
  simp only [hF, sin_two_pi, sin_zero, zero_mul, mul_zero, zero_div, arctan_zero, add_zero,
    sub_zero]

end PhysicsMath.Mathematics
