module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.Basic

/-!
# Roots of a real quadratic in the upper half plane

A real quadratic equation has a root in the upper half plane iff its discriminant is negative.
Pure algebra; no physical assumption is used.

## Main results
- `exists_im_pos_root_iff`
-/

@[expose] public section

open Complex

namespace PhysicsMath.Mathematics

/-- `a ω² + b ω + c = 0` with real `a > 0`, `b`, `c` has a root with positive imaginary part iff
`b² < 4ac`. -/
theorem exists_im_pos_root_iff {a b c : ℝ} (ha : 0 < a) :
    (∃ ω : ℂ, 0 < ω.im ∧ (a : ℂ) * ω ^ 2 + b * ω + c = 0) ↔ b ^ 2 < 4 * a * c := by
  constructor
  · rintro ⟨ω, hω, h⟩
    have re := congrArg Complex.re h
    have im := congrArg Complex.im h
    simp only [pow_two, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_re, zero_im,
      zero_mul, sub_zero, add_zero] at re im
    have x : 2 * a * ω.re + b = 0 := by
      have : ω.im * (2 * a * ω.re + b) = 0 := by linear_combination im
      exact (mul_eq_zero.1 this).resolve_left hω.ne'
    have key : 4 * a * c - b ^ 2 = (2 * a * ω.im) ^ 2 := by
      linear_combination 4 * a * re - (2 * a * ω.re + b) * x
    have : 0 < (2 * a * ω.im) ^ 2 := by positivity
    linarith
  · intro h
    set s := √(4 * a * c - b ^ 2) with hs
    have s2 : s ^ 2 = 4 * a * c - b ^ 2 := Real.sq_sqrt (by linarith)
    have s0 : 0 < s := Real.sqrt_pos.2 (by linarith)
    refine ⟨((-b / (2 * a) : ℝ) : ℂ) + ((s / (2 * a) : ℝ) : ℂ) * I, ?_, ?_⟩
    · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_zero, mul_one, add_zero,
        zero_add]
      positivity
    · have s2' : (s : ℂ) ^ 2 = 4 * a * c - b ^ 2 := by exact_mod_cast s2
      have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
      push_cast
      field_simp
      linear_combination (s : ℂ) ^ 2 * I_sq - s2'

end PhysicsMath.Mathematics
