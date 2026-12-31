module

public import Mathlib.Algebra.Group.Basic

/-!
# The product of two conjugates

## Main results
- `conj_mul_conj`: `(x a y) (x b y) = x (a b) y` if `y x = 1`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

/-- **Conjugation is multiplicative**: `(x a y) (x b y) = x (a b) y` if `y x = 1`, for instance for
`y = x*` and a unitary `x`. -/
theorem conj_mul_conj {M : Type*} [Monoid M] {x y : M} (h : y * x = 1) (a b : M) :
    x * a * y * (x * b * y) = x * (a * b) * y := by
  simp only [mul_assoc]
  rw [← mul_assoc y x, h, one_mul]

end PhysicsMath.Mathematics
