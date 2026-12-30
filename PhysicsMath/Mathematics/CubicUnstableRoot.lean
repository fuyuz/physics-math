module

public import PhysicsMath.Mathematics.RouthHurwitzCubic

/-!
# A root with positive real part when the criterion of Routh and Hurwitz fails

For `z³ + a₂z² + a₁z + a₀` with positive coefficients and `a₂ a₁ < a₀` there is a root with
positive real part, not only one with nonnegative real part. Pure algebra; no physical assumption
is used.

## Main results
- `exists_re_pos_of_cubic`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Complex

/-- **A cubic with positive coefficients and `a₂ a₁ < a₀` has a root with positive real part.** -/
theorem exists_re_pos_of_cubic {a₂ a₁ a₀ : ℝ} (h2 : 0 < a₂) (h1 : 0 < a₁) (h0 : 0 < a₀)
    (h : a₂ * a₁ < a₀) : ∃ z : ℂ, z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀ = 0 ∧ 0 < z.re := by
  have hn := mt (forall_re_neg_of_cubic_iff h2 h1 h0).1 (not_lt.2 h.le)
  push Not at hn
  obtain ⟨z, hz, hre⟩ := hn
  refine ⟨z, hz, hre.lt_of_ne fun he => ?_⟩
  -- a root on the imaginary axis forces `a₀ = a₂ a₁`
  have e : z = z.im * I := by
    conv_lhs => rw [← re_add_im z, ← he]
    rw [ofReal_zero, zero_add]
  rw [e] at hz
  set y := z.im
  have hz' : ((a₀ - a₂ * y ^ 2 : ℝ) : ℂ) + ((a₁ * y - y ^ 3 : ℝ) : ℂ) * I = 0 := by
    push_cast
    linear_combination hz - ((y : ℂ) ^ 3 * I + (a₂ : ℂ) * (y : ℂ) ^ 2) * I_sq
  have hr : a₀ - a₂ * y ^ 2 = 0 := by
    have := congrArg re hz'
    rwa [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero, zero_re] at this
  have hi : a₁ * y - y ^ 3 = 0 := by
    have := congrArg im hz'
    rwa [add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add, zero_im] at this
  have hy : y ≠ 0 := fun hy => by
    rw [hy] at hr
    linarith [show a₂ * (0 : ℝ) ^ 2 = 0 by ring]
  have hy2 : y ^ 2 = a₁ :=
    mul_left_cancel₀ hy (by linear_combination -hi)
  rw [hy2] at hr
  linarith

end PhysicsMath.Mathematics
