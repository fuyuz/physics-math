module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Counting the elements of `Fin M` in an interval

## Main results
- `card_filter_val_bounds`: for `hi ≤ M` there are `hi - lo` elements with `lo ≤ x < hi`
-/

@[expose] public section

open Finset

namespace PhysicsMath.Mathematics

/-- The number of elements of `Fin M` from `lo` up to, but not including, `hi ≤ M`. -/
theorem card_filter_val_bounds {M lo hi : ℕ} (h : hi ≤ M) :
    (univ.filter fun x : Fin M => lo ≤ x.val ∧ x.val < hi).card = hi - lo := by
  have e : (univ.filter fun x : Fin M => lo ≤ x.val ∧ x.val < hi).map Fin.valEmbedding
      = Finset.Ico lo hi := by
    ext z
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hz
      exact ⟨⟨z, by omega⟩, hz, rfl⟩
  rw [← card_map Fin.valEmbedding, e, Nat.card_Ico]

end PhysicsMath.Mathematics
