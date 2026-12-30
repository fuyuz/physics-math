module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Chebyshev's sum inequality in its strict form

Two functions on a finite set that increase together have a positive correlation, unless they are
constant together. Pure mathematics; no physical assumption is used.

## Main results
- `sum_mul_sum_lt_card_mul_sum`
-/

@[expose] public section

open Finset

namespace PhysicsMath.Mathematics

/-- `(∑ f)(∑ g) < card · ∑ f g` if `f` and `g` increase together and both differ somewhere. -/
theorem sum_mul_sum_lt_card_mul_sum {ι : Type*} [Fintype ι] {f g : ι → ℝ}
    (h : ∀ i j, 0 ≤ (f i - f j) * (g i - g j)) {a b : ι} (hab : 0 < (f a - f b) * (g a - g b)) :
    (∑ i, f i) * ∑ i, g i < Fintype.card ι * ∑ i, f i * g i := by
  have key : ∑ i, ∑ j, (f i - f j) * (g i - g j)
      = 2 * (Fintype.card ι * ∑ i, f i * g i - (∑ i, f i) * ∑ i, g i) := by
    have e : ∀ i j, (f i - f j) * (g i - g j)
        = f i * g i + f j * g j - f i * g j - f j * g i := fun i j => by ring
    simp only [e, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
      ← mul_sum, ← sum_mul]
    ring
  have pos : 0 < ∑ i, ∑ j, (f i - f j) * (g i - g j) :=
    sum_pos' (fun i _ => sum_nonneg fun j _ => h i j)
      ⟨a, mem_univ _, sum_pos' (fun j _ => h a j) ⟨b, mem_univ _, hab⟩⟩
  linarith

end PhysicsMath.Mathematics
