module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.Trigonometric

/-!
# Comparison for the Riccati inequality `y' ≤ h² - y²`

A solution of `y' ≤ h² - y²` with `y ≥ h > 0` lies below `h coth (h (t - t₀))`, the solution of the
equation that is infinite at `t₀`:
`y² - h² ≤ h²/sinh² (h (t - t₀))`. So `y` approaches `h` exponentially fast. Pure analysis; no
physical assumption is used.

## Main results
- `sq_sub_sq_le_div_sinh_sq`
-/

@[expose] public section

open Set Real

namespace PhysicsMath.Mathematics

/-- **Comparison with `h coth`**: if `y' ≤ h² - y²` and `h ≤ y` on `[t₀, t₁]`, with `h > 0` and
`t₀ < t₁`, then `y(t₁)² - h² ≤ h²/sinh² (h (t₁ - t₀))`. -/
theorem sq_sub_sq_le_div_sinh_sq {y y' : ℝ → ℝ} {h t₀ t₁ : ℝ} (hh : 0 < h) (ht : t₀ < t₁)
    (hy : ∀ t ∈ Icc t₀ t₁, HasDerivAt y (y' t) t) (hle : ∀ t ∈ Icc t₀ t₁, y' t ≤ h ^ 2 - y t ^ 2)
    (hge : ∀ t ∈ Icc t₀ t₁, h ≤ y t) :
    y t₁ ^ 2 - h ^ 2 ≤ h ^ 2 / sinh (h * (t₁ - t₀)) ^ 2 := by
  have h₀ : t₀ ∈ Icc t₀ t₁ := left_mem_Icc.2 ht.le
  have h₁ : t₁ ∈ Icc t₀ t₁ := right_mem_Icc.2 ht.le
  have hcont : ContinuousOn y (Icc t₀ t₁) := fun t ht' => (hy t ht').continuousAt.continuousWithinAt
  have hanti : AntitoneOn y (Icc t₀ t₁) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := y') (convex_Icc _ _) hcont
      (fun t ht' => (hy t (interior_subset ht')).hasDerivWithinAt) fun t ht' => ?_
    have h2 := hge t (interior_subset ht')
    nlinarith [hle t (interior_subset ht')]
  rcases (hge t₁ h₁).eq_or_lt with heq | hlt
  · rw [← heq, sub_self]
    positivity
  have hgt : ∀ t ∈ Icc t₀ t₁, h < y t := fun t ht' => hlt.trans_le (hanti ht' h₁ ht'.2)
  -- `artanh (h/y) - h t` does not decrease
  set f : ℝ → ℝ := fun t => (log (y t + h) - log (y t - h)) / 2 - h * t with hf
  have hfd : ∀ t ∈ Icc t₀ t₁,
      HasDerivAt f ((y' t / (y t + h) - y' t / (y t - h)) / 2 - h) t := fun t ht' => by
    have h2 := hgt t ht'
    have hp : y t + h ≠ 0 := by linarith
    have hm : y t - h ≠ 0 := by linarith
    refine (((((hy t ht').add_const h).log hp).fun_sub (((hy t ht').sub_const h).log hm)).div_const
      2).fun_sub ((hasDerivAt_id t).const_mul h) |>.congr_deriv ?_
    rw [mul_one]
  have hmono : MonotoneOn f (Icc t₀ t₁) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t ht' => (hfd t ht').continuousAt.continuousWithinAt)
      (fun t ht' => (hfd t (interior_subset ht')).hasDerivWithinAt) fun t ht' => ?_
    have h2 := hgt t (interior_subset ht')
    have hp : 0 < y t + h := by linarith
    have hm : 0 < y t - h := by linarith
    have e : (y' t / (y t + h) - y' t / (y t - h)) / 2 - h
        = h * (-y' t - (y t ^ 2 - h ^ 2)) / ((y t + h) * (y t - h)) := by
      field_simp
      ring
    rw [e]
    refine div_nonneg (mul_nonneg hh.le ?_) (mul_pos hp hm).le
    linarith [hle t (interior_subset ht')]
  have h2 := hmono h₀ h₁ ht.le
  have hp₀ : 0 < y t₀ + h := by linarith [hgt t₀ h₀]
  have hm₀ : 0 < y t₀ - h := by linarith [hgt t₀ h₀]
  have hp₁ : 0 < y t₁ + h := by linarith [hgt t₁ h₁]
  have hm₁ : 0 < y t₁ - h := by linarith [hgt t₁ h₁]
  have h3 : log (y t₀ - h) ≤ log (y t₀ + h) := log_le_log hm₀ (by linarith)
  set τ := h * (t₁ - t₀) with hτ
  have hτ0 : 0 < τ := mul_pos hh (sub_pos.2 ht)
  have h4 : 2 * τ ≤ log (y t₁ + h) - log (y t₁ - h) := by
    simp only [hf] at h2
    rw [hτ]
    linarith
  have h5 : exp τ ^ 2 * (y t₁ - h) ≤ y t₁ + h := by
    have e : exp (2 * τ) = exp τ ^ 2 := by rw [sq, ← exp_add, two_mul]
    have := exp_le_exp.2 h4
    rw [e, exp_sub, exp_log hp₁, exp_log hm₁, le_div_iff₀ hm₁] at this
    exact this
  -- translate into hyperbolic functions
  have hE : 1 < exp τ := one_lt_exp_iff.2 hτ0
  have hE2 : 0 < exp τ ^ 2 - 1 := by nlinarith
  have h6 : y t₁ ≤ h * (exp τ ^ 2 + 1) / (exp τ ^ 2 - 1) := by
    rw [le_div_iff₀ hE2]
    linarith
  have h7 : h ^ 2 / sinh τ ^ 2
      = (h * (exp τ ^ 2 + 1) / (exp τ ^ 2 - 1)) ^ 2 - h ^ 2 := by
    have hE0 := (exp_pos τ).ne'
    have hs : sinh τ = (exp τ ^ 2 - 1) / (2 * exp τ) := by
      rw [sinh_eq, exp_neg]
      field_simp
    rw [hs]
    have := hE2.ne'
    field_simp
    ring
  rw [h7]
  have hy0 : 0 ≤ y t₁ := by linarith
  linarith [pow_le_pow_left₀ hy0 h6 2]

end PhysicsMath.Mathematics
