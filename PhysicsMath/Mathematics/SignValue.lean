module

public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Data.Int.Cast.Lemmas

/-!
# The value of a sign as a real number

A spin, or the colour of a ball, is a sign `u : ℤˣ`. This file gives the monoid homomorphism to `ℝ`
with the values `±1`. It is pure algebra; no physical assumption is used.

## Main definitions
- `signValue`: the value `±1 : ℝ` of a sign `ℤˣ`

## Main results
- `signValue_eq_or`, `abs_signValue`, `signValue_mul_self`: it is `1` or `-1`
- `exp_mul_signValue`: `exp (k s) = cosh k + sinh k · s`
-/

@[expose] public section

open Real

namespace PhysicsMath.Mathematics

/-- The value `±1` of a sign, as a real number. -/
def signValue : ℤˣ →* ℝ :=
  (Int.castRingHom ℝ).toMonoidHom.comp (Units.coeHom ℤ)

@[simp] theorem signValue_one : signValue 1 = 1 := map_one _

@[simp] theorem signValue_neg_one : signValue (-1) = -1 := by simp [signValue]

@[simp] theorem signValue_neg (u : ℤˣ) : signValue (-u) = -signValue u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

theorem signValue_eq_or (u : ℤˣ) : signValue u = 1 ∨ signValue u = -1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

theorem signValue_mul_self (u : ℤˣ) : signValue u * signValue u = 1 := by
  rw [← map_mul, Int.units_mul_self, map_one]

theorem abs_signValue (u : ℤˣ) : |signValue u| = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- `exp (k s) = cosh k + sinh k · s` for `s = ±1`. -/
theorem exp_mul_signValue (k : ℝ) (u : ℤˣ) :
    exp (k * signValue u) = cosh k + sinh k * signValue u := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp [cosh_add_sinh]
  · simp [← sub_eq_add_neg, cosh_sub_sinh]

end PhysicsMath.Mathematics
