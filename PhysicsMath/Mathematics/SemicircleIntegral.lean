module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Integrals of a semicircle over a linear function

The integrals of `√((x - a)(b - x))` alone and divided by `x`, which appear in the actions of the
oscillator, of the Morse potential and of the inverse-square law.

## Main results
- `integral_sqrt_sq_sub_sq`: `∫_{-A}^{A} √(A² - x²) = πA²/2`
- `integral_sqrt_div_one_sub`: `∫_{-s}^{s} √(s² - u²)/(1 - u) = π(1 - √(1 - s²))`
- `integral_sqrt_mul_sub_div`: `∫_a^b √((x - a)(b - x))/x = π((a + b)/2 - √(ab))`
-/

@[expose] public section

open Real Set intervalIntegral

namespace PhysicsMath.Mathematics

/-- The area of a half disc. -/
theorem integral_sqrt_sq_sub_sq {A : ℝ} (hA : 0 ≤ A) :
    ∫ x in (-A)..A, √(A ^ 2 - x ^ 2) = π * A ^ 2 / 2 := by
  have h := mul_integral_comp_mul_left (f := fun x => √(A ^ 2 - x ^ 2)) (a := -1) (b := 1) A
  rw [mul_neg_one, mul_one] at h
  have e : (fun x => √(A ^ 2 - (A * x) ^ 2)) = fun x => A * √(1 - x ^ 2) := funext fun x => by
    rw [mul_pow, ← mul_one_sub, sqrt_mul (sq_nonneg A), sqrt_sq hA]
  rw [← h, e, intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq]
  ring

/-- `∫_{-π/2}^{π/2} s² cos² θ/(1 - s sin θ) = π(1 - √(1 - s²))`. -/
private theorem integral_sq_cos_div {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) :
    ∫ θ in (-(π / 2))..(π / 2), (s * cos θ) ^ 2 / (1 - s * sin θ)
      = π * (1 - √(1 - s ^ 2)) := by
  set r := √(1 - s ^ 2) with hr
  have r2 : r ^ 2 = 1 - s ^ 2 := sq_sqrt (by nlinarith)
  have r0 : 0 < r := sqrt_pos.2 (by nlinarith)
  have d0 : ∀ θ, 0 < 1 - s * sin θ := fun θ => by nlinarith [sin_le_one θ, neg_one_le_sin θ]
  have d1 : ∀ θ, 0 < 1 + r - s * sin θ := fun θ => by linarith [d0 θ]
  set w : ℝ → ℝ := fun θ => s * cos θ / (1 + r - s * sin θ)
  set F : ℝ → ℝ := fun θ => θ - s * cos θ - r * (θ - 2 * arctan (w θ))
  have d : ∀ θ, HasDerivAt F ((s * cos θ) ^ 2 / (1 - s * sin θ)) θ := fun θ => by
    have dw : HasDerivAt w ((-(s * sin θ) * (1 + r - s * sin θ) - s * cos θ * -(s * cos θ))
        / (1 + r - s * sin θ) ^ 2) θ := by
      refine (((hasDerivAt_cos θ).const_mul s).div
        (((hasDerivAt_sin θ).const_mul s).const_sub (1 + r)) (d1 θ).ne').congr_deriv ?_
      ring
    have h := ((hasDerivAt_id θ).sub ((hasDerivAt_cos θ).const_mul s)).sub
      (((hasDerivAt_id θ).sub (dw.arctan.const_mul 2)).const_mul r)
    refine h.congr_deriv ?_
    have e : 1 + w θ ^ 2 = 2 * (1 + r) * (1 - s * sin θ) / (1 + r - s * sin θ) ^ 2 := by
      have := (d1 θ).ne'
      simp only [w]
      field_simp
      linear_combination s ^ 2 * sin_sq_add_cos_sq θ + r2
    have a : 2 * (1 / (1 + w θ ^ 2) * ((-(s * sin θ) * (1 + r - s * sin θ)
        - s * cos θ * -(s * cos θ)) / (1 + r - s * sin θ) ^ 2))
        = 1 - r / (1 - s * sin θ) := by
      have h1 := (d1 θ).ne'
      have h2 := (d0 θ).ne'
      have h3 : 1 + r ≠ 0 := by positivity
      rw [e]
      field_simp
      linear_combination s ^ 2 * sin_sq_add_cos_sq θ + r2
    have h2 := (d0 θ).ne'
    rw [a]
    field_simp
    linear_combination (-s ^ 2) * sin_sq_add_cos_sq θ - r2
  have c : Continuous fun θ => (s * cos θ) ^ 2 / (1 - s * sin θ) :=
    (by fun_prop : Continuous fun θ => (s * cos θ) ^ 2).div (by fun_prop) fun θ => (d0 θ).ne'
  rw [integral_eq_sub_of_hasDerivAt (fun θ _ => d θ) (c.intervalIntegrable _ _)]
  simp only [F, w, cos_neg, cos_pi_div_two, mul_zero, zero_div, arctan_zero]
  ring

theorem integral_sqrt_div_one_sub {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) :
    ∫ u in (-s)..s, √(s ^ 2 - u ^ 2) / (1 - u) = π * (1 - √(1 - s ^ 2)) := by
  have hp : -(π / 2) ≤ π / 2 := by linarith [pi_pos]
  have g : ContinuousOn (fun u => √(s ^ 2 - u ^ 2) / (1 - u))
      ((fun θ => s * sin θ) '' uIcc (-(π / 2)) (π / 2)) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    rintro _ ⟨θ, -, rfl⟩
    nlinarith [sin_le_one θ, neg_one_le_sin θ]
  have h := integral_comp_mul_deriv' (a := -(π / 2)) (b := π / 2) (f := fun θ => s * sin θ)
    (f' := fun θ => s * cos θ) (g := fun u => √(s ^ 2 - u ^ 2) / (1 - u))
    (fun θ _ => (hasDerivAt_sin θ).const_mul s) (by fun_prop) g
  simp only [sin_neg, sin_pi_div_two, mul_neg, mul_one] at h
  rw [← h, ← integral_sq_cos_div hs hs1]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [uIcc_of_le hp] at hθ
  have c : 0 ≤ cos θ := cos_nonneg_of_mem_Icc hθ
  have e : s ^ 2 - (s * sin θ) ^ 2 = (s * cos θ) ^ 2 := by
    linear_combination (-s ^ 2) * sin_sq_add_cos_sq θ
  simp only [Function.comp_apply]
  rw [e, sqrt_sq (mul_nonneg hs c)]
  ring

theorem integral_sqrt_mul_sub_div {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in a..b, √((x - a) * (b - x)) / x = π * ((a + b) / 2 - √(a * b)) := by
  set c := (a + b) / 2 with hc
  set s := (b - a) / (a + b) with hs
  have c0 : 0 < c := by
    rw [hc]
    linarith
  have s0 : 0 ≤ s := div_nonneg (sub_nonneg.2 hab) (by linarith)
  have s1 : s < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have cs : c * s = (b - a) / 2 := by
    have : a + b ≠ 0 := by linarith
    rw [hc, hs]
    field_simp
  have h := integral_comp_sub_mul (fun x => √((x - a) * (b - x)) / x) (a := -s) (b := s) c0.ne' c
  have ea : c - c * s = a := by
    rw [cs, hc]
    ring
  have eb : c - c * -s = b := by
    rw [mul_neg, sub_neg_eq_add, cs, hc]
    ring
  have ef : (fun u => √((c - c * u - a) * (b - (c - c * u))) / (c - c * u))
      = fun u => √(s ^ 2 - u ^ 2) / (1 - u) := funext fun u => by
    have e : (c - c * u - a) * (b - (c - c * u)) = c ^ 2 * (s ^ 2 - u ^ 2) := by
      have e1 : c - c * u - a = c * s - c * u := by
        rw [cs, hc]
        ring
      have e2 : b - (c - c * u) = c * s + c * u := by
        rw [cs, hc]
        ring
      rw [e1, e2]
      ring
    rw [e, sqrt_mul (sq_nonneg c), sqrt_sq c0.le, ← mul_one_sub, mul_div_mul_left _ _ c0.ne']
  rw [ea, eb, ef, integral_sqrt_div_one_sub s0 s1, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ c0.ne'] at h
  have root : c * √(1 - s ^ 2) = √(a * b) := by
    have e : a * b = c ^ 2 * (1 - s ^ 2) := by
      have e1 : c ^ 2 * (1 - s ^ 2) = c ^ 2 - (c * s) ^ 2 := by ring
      rw [e1, cs, hc]
      ring
    rw [e, sqrt_mul (sq_nonneg c), sqrt_sq c0.le]
  rw [← h, ← root]
  ring

end PhysicsMath.Mathematics
