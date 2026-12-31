module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# A polynomial without partial derivatives is constant

## Main results
- `eq_C_of_pderiv_eq_zero`: in characteristic zero
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open MvPolynomial

/-- In characteristic zero, a polynomial all of whose partial derivatives vanish is constant. -/
theorem eq_C_of_pderiv_eq_zero {σ R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {g : MvPolynomial σ R} (h : ∀ i, pderiv i g = 0) : g = C (constantCoeff g) := by
  classical
  refine MvPolynomial.ext _ _ fun m => ?_
  by_cases hm : m = 0
  · rw [hm, coeff_C, ite_eq_left rfl, constantCoeff_eq]
  rw [coeff_C, ite_eq_right hm]
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hm
  rw [zero_apply] at hi
  have c := congrArg (fun q : MvPolynomial σ R => q.coeff (m - Finsupp.single i 1)) (h i)
  have e : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))
  simp only [coeff_pderiv, e, AddMonoidAlgebra.coeff_zero, zero_apply] at c
  rw [mul_eq_zero] at c
  refine c.resolve_right ?_
  exact Nat.cast_add_one_ne_zero _

end PhysicsMath.Mathematics
