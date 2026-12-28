module

public import Mathlib.Algebra.Group.Commute.Basic
public import Mathlib.Algebra.Ring.Commute

/-!
# Products of anticommuting elements

If each of `a`, `b` anticommutes with each of `c`, `d` in a ring, then `a b` commutes with `c d`.

## Main results
- `commute_mul_mul_of_anticommute`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

variable {R : Type*} [Ring R] {a b c d : R}

/-- Products of two elements of anticommuting families commute. -/
theorem commute_mul_mul_of_anticommute (hac : a * c + c * a = 0) (had : a * d + d * a = 0)
    (hbc : b * c + c * b = 0) (hbd : b * d + d * b = 0) : Commute (a * b) (c * d) := by
  have h : ∀ x y : R, x * y + y * x = 0 → SemiconjBy x y (-y) := fun x y hxy => by
    rw [SemiconjBy, neg_mul]
    exact eq_neg_of_add_eq_zero_left hxy
  have key : ∀ x : R, x * c + c * x = 0 → x * d + d * x = 0 → Commute x (c * d) := by
    intro x hc hd
    have := (h x c hc).mul_right (h x d hd)
    rwa [neg_mul_neg] at this
  exact (key a hac had).mul_left (key b hbc hbd)

end PhysicsMath.Mathematics
