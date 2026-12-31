module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.Mathematics.DecayBound
public import PhysicsMath.Mathematics.PositivePartRpow

/-!
# Comparison with the logistic equation

A nonnegative function with `y' ≤ 2(y - y²)` stays below the solution of `z' = 2(z - z²)` with the
same initial value. Pure analysis; no physical assumption is used.

## Main results
- `le_logistic_of_hasDerivAt`
-/

@[expose] public section

open Real

namespace PhysicsMath.Mathematics

/-- **Comparison with the logistic solution** `y₀ e^{2t} / (1 + y₀ (e^{2t} - 1))`. -/
theorem le_logistic_of_hasDerivAt {y y' : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hy : ∀ s, 0 ≤ s → HasDerivAt y (y' s) s) (h0 : ∀ s, 0 ≤ s → 0 ≤ y s)
    (h : ∀ s, 0 ≤ s → y' s ≤ 2 * (y s - y s ^ 2)) :
    y t ≤ y 0 * exp (2 * t) / (1 + y 0 * (exp (2 * t) - 1)) := by
  set z : ℝ → ℝ := fun s => y 0 * exp (2 * s) / (1 + y 0 * (exp (2 * s) - 1)) with hz
  have y00 : 0 ≤ y 0 := h0 0 le_rfl
  have den : ∀ s, 0 ≤ s → 0 < 1 + y 0 * (exp (2 * s) - 1) := fun s hs => by
    have : 1 ≤ exp (2 * s) := one_le_exp (by linarith)
    have := mul_nonneg y00 (sub_nonneg.2 this)
    linarith
  have z0 : ∀ s, 0 ≤ s → 0 ≤ z s := fun s hs =>
    div_nonneg (mul_nonneg y00 (exp_pos _).le) (den s hs).le
  have dz : ∀ s, 0 ≤ s → HasDerivAt z (2 * (z s - z s ^ 2)) s := fun s hs => by
    have e : HasDerivAt (fun s => exp (2 * s)) (exp (2 * s) * 2) s := by
      simpa using ((hasDerivAt_id s).const_mul 2).exp
    refine ((e.const_mul (y 0)).fun_div (((e.sub_const 1).const_mul (y 0)).const_add 1)
      (den s hs).ne').congr_deriv ?_
    have := (den s hs).ne'
    simp only [hz]
    field_simp
  set p : ℝ → ℝ := fun s => max (y s - z s) 0 with hp
  -- the square of the positive part of the difference grows at most like `e^{4s}`
  have dp : ∀ s, 0 ≤ s → HasDerivAt (fun s => p s ^ (2 : ℝ))
      (2 * p s * (y' s - 2 * (z s - z s ^ 2))) s := fun s hs => by
    have := (hasDerivAt_max_zero_rpow one_lt_two (y s - z s)).comp s ((hy s hs).sub (dz s hs))
    refine this.congr_deriv ?_
    rw [show (2 : ℝ) - 1 = 1 by norm_num, rpow_one]
  have bound : ∀ s, 0 ≤ s → 2 * p s * (y' s - 2 * (z s - z s ^ 2)) ≤ -(-4) * p s ^ (2 : ℝ) := by
    intro s hs
    have p0 : 0 ≤ p s := le_max_right _ _
    have pp : p s * (y s - z s) = p s ^ 2 := by
      simp only [hp]
      rcases le_total (y s - z s) 0 with h | h
      · rw [max_eq_right h]
        ring
      · rw [max_eq_left h]
        ring
    rw [rpow_two, neg_neg]
    have h1 := mul_le_mul_of_nonneg_left (h s hs) p0
    have h2 : 0 ≤ p s ^ 2 * (y s + z s) :=
      mul_nonneg (sq_nonneg _) (add_nonneg (h0 s hs) (z0 s hs))
    have e : p s * (2 * (y s - y s ^ 2) - 2 * (z s - z s ^ 2))
        = 2 * p s ^ 2 * (1 - y s - z s) := by
      linear_combination 2 * (1 - y s - z s) * pp
    linarith
  have main := le_mul_exp_neg_of_hasDerivAt (T := t) (c := -4) (E := fun s => p s ^ (2 : ℝ))
    (fun s hs => dp s hs.1) (fun s hs => bound s hs.1) (t := t) ⟨ht, le_rfl⟩
  have start : p 0 = 0 := by
    have : z 0 = y 0 := by simp [hz]
    simp [hp, this]
  rw [start, rpow_two, rpow_two, zero_pow two_ne_zero, zero_mul] at main
  have pt : p t = 0 := eq_zero_of_pow_eq_zero (le_antisymm main (sq_nonneg _))
  have e : y t - z t ≤ p t := le_max_left _ _
  rw [pt] at e
  exact sub_nonpos.1 e

end PhysicsMath.Mathematics
