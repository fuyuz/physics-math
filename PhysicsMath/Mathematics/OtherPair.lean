module

public import Mathlib.Logic.Function.Basic

/-!
# Two different pairs

A fact of combinatorics. No physical assumption is used.

## Main results
- `exists_of_other_pair`: two different pairs of a symmetric relation give two pairs that each
  have an element outside the other
-/

@[expose] public section

namespace PhysicsMath.Mathematics

/-- Two different pairs have an element each that does not belong to the other pair. -/
theorem exists_of_other_pair {α : Type*} {P : α → α → Prop} (hP : ∀ p q, P p q → P q p)
    {i j a b : α} (hij : i ≠ j) (hab : a ≠ b) (h1 : P i j) (h2 : P a b)
    (hne : ¬(a = i ∧ b = j ∨ a = j ∧ b = i)) :
    ∃ p p' q q' : α, p ≠ p' ∧ q ≠ q' ∧ p ≠ q ∧ p ≠ q' ∧ q ≠ p' ∧ P p p' ∧ P q q' := by
  rw [not_or, not_and, not_and] at hne
  by_cases hai : a = i
  · subst hai
    have hbj : b ≠ j := hne.1 rfl
    exact ⟨j, a, b, a, hij.symm, hab.symm, hbj.symm, hij.symm, hab.symm, hP _ _ h1, hP _ _ h2⟩
  by_cases haj : a = j
  · subst haj
    have hbi : b ≠ i := hne.2 rfl
    exact ⟨i, a, b, a, hij, hab.symm, hbi.symm, hij, hab.symm, h1, hP _ _ h2⟩
  by_cases hbi : b = i
  · subst hbi
    exact ⟨j, b, a, b, hij.symm, hab, Ne.symm haj, hij.symm, hai, hP _ _ h1, h2⟩
  exact ⟨i, j, a, b, hij, hab, Ne.symm hai, Ne.symm hbi, haj, h1, h2⟩

end PhysicsMath.Mathematics
