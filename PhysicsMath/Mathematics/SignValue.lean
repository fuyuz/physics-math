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

/-- A function of finitely many signs that changes by at most `d_j` when the sign `j` is reversed
changes by at most `∑_j d_j` between any two configurations. -/
theorem abs_sub_le_sum_of_update_neg {V : Type*} [Fintype V] [DecidableEq V]
    {f : (V → ℤˣ) → ℝ} {d : V → ℝ} (h : ∀ j σ, |f (Function.update σ j (-σ j)) - f σ| ≤ d j)
    (σ τ : V → ℤˣ) : |f τ - f σ| ≤ ∑ j, d j := by
  have key : ∀ s : Finset V, |f (s.piecewise τ σ) - f σ| ≤ ∑ j ∈ s, d j := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.piecewise_insert]
      refine (abs_sub_le _ (f (s.piecewise τ σ)) _).trans (add_le_add ?_ ih)
      have hσ : s.piecewise τ σ j = σ j := s.piecewise_eq_of_notMem _ _ hj
      rcases eq_or_ne (τ j) (σ j) with e | e
      · rw [e, ← hσ, Function.update_eq_self, sub_self, abs_zero]
        exact (abs_nonneg _).trans (h j σ)
      · have e' : τ j = -s.piecewise τ σ j := by
          rw [hσ]
          exact Int.units_ne_iff_eq_neg.1 e
        rw [e']
        exact h j _
  simpa using key Finset.univ

end PhysicsMath.Mathematics
