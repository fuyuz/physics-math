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
  have hp : ∀ t ∈ Icc t₀ t₁, 0 < y t + h := fun t ht' => by linarith [hge t ht']
  -- `(y - h)/(y + h) e^(2 h t)` does not increase
  set f : ℝ → ℝ := fun t => (y t - h) / (y t + h) * exp (2 * h * t) with hf
  have hfd : ∀ t ∈ Icc t₀ t₁, HasDerivAt f
      (2 * h * exp (2 * h * t) * (y' t - (h ^ 2 - y t ^ 2)) / (y t + h) ^ 2) t := fun t ht' => by
    have hne := (hp t ht').ne'
    refine ((((hy t ht').sub_const h).fun_div ((hy t ht').add_const h) hne).fun_mul
      ((hasDerivAt_id t).const_mul (2 * h)).exp).congr_deriv ?_
    simp only [id_eq]
    field_simp
    ring
  have hanti : AntitoneOn f (Icc t₀ t₁) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t ht' => (hfd t ht').continuousAt.continuousWithinAt)
      (fun t ht' => (hfd t (interior_subset ht')).hasDerivWithinAt) fun t ht' => ?_
    refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ?_ ?_) (sq_nonneg _)
    · positivity
    · linarith [hle t (interior_subset ht')]
  set τ := h * (t₁ - t₀) with hτ
  have hτ0 : 0 < τ := mul_pos hh (sub_pos.2 ht)
  have h5 : exp τ ^ 2 * (y t₁ - h) ≤ y t₁ + h := by
    have e : exp (2 * h * t₁) = exp τ ^ 2 * exp (2 * h * t₀) := by
      rw [sq, ← exp_add, ← exp_add, hτ]
      congr 1
      ring
    have h2 : (y t₁ - h) / (y t₁ + h) * exp τ ^ 2 ≤ 1 := by
      refine le_of_mul_le_mul_right ?_ (exp_pos (2 * h * t₀))
      have h3 : (y t₀ - h) / (y t₀ + h) ≤ 1 := (div_le_one (hp t₀ h₀)).2 (by linarith)
      have h4 := (hanti h₀ h₁ ht.le).trans (mul_le_of_le_one_left (exp_pos _).le h3)
      simp only [hf] at h4
      rw [e, ← mul_assoc] at h4
      rwa [one_mul]
    rw [div_mul_eq_mul_div, div_le_one (hp t₁ h₁), mul_comm] at h2
    exact h2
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
  have hy0 : 0 ≤ y t₁ := hh.le.trans (hge t₁ h₁)
  linarith [pow_le_pow_left₀ hy0 h6 2]

end PhysicsMath.Mathematics
