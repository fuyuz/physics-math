module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.BigOperators

/-!
# Averaging over one fair coin among many

A sum over all outcomes of finitely many coins does not change if one coin is tossed again and the
two results are averaged, also if the choice of the coin depends on the other coins. Pure
mathematics; no physical assumption is used.

## Main results
- `sum_sum_update_bool`: `∑_b ∑_c F (b with coin x b set to c) = 2 ∑_b F b`
-/

@[expose] public section

open Finset

namespace PhysicsMath.Mathematics

/-- Tossing one coin again and summing both results doubles the sum over all outcomes. The coin
`x b` may depend on the outcome `b`, if it does not depend on its own result. -/
theorem sum_sum_update_bool {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (x : (ι → Bool) → ι) (hx : ∀ b c, x (Function.update b (x b) c) = x b)
    (F : (ι → Bool) → M) : ∑ b, ∑ c, F (Function.update b (x b) c) = 2 • ∑ b, F b := by
  set σ : (ι → Bool) × Bool → (ι → Bool) × Bool :=
    fun p => (Function.update p.1 (x p.1) p.2, p.1 (x p.1)) with hσ
  have hinv : Function.Involutive σ := fun p => by
    simp [hσ, hx]
  have h : ∑ p : (ι → Bool) × Bool, F (Function.update p.1 (x p.1) p.2)
      = ∑ p : (ι → Bool) × Bool, F p.1 :=
    Equiv.sum_comp hinv.toPerm fun p => F p.1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  rw [h]
  simp only [sum_const, card_univ, Fintype.card_bool, sum_nsmul]

end PhysicsMath.Mathematics
