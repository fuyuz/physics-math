module

public import PhysicsMath.Mathematics.UniformAverage

/-!
# A sequence with a uniform average is bounded

## Main results
- `HasUniformAverage.exists_abs_sub_le`
-/

@[expose] public section

open Finset

namespace PhysicsMath.Mathematics

/-- A sequence with a uniform average is bounded: a single term is the difference of the sums over
two long blocks. -/
theorem HasUniformAverage.exists_abs_sub_le {f : ℕ → ℝ} {a : ℝ} (h : HasUniformAverage f a) :
    ∃ M, ∀ j, |f j - a| ≤ M := by
  obtain ⟨ℓ, h⟩ := h 1 one_pos
  refine ⟨1 * ((ℓ + 1 : ℕ) : ℝ) + 1 * (ℓ : ℝ), fun s => ?_⟩
  have h1 := h (ℓ + 1) (Nat.le_succ ℓ) s
  rw [sum_range_succ', add_zero] at h1
  have h2 := h ℓ le_rfl (s + 1)
  simp only [add_right_comm s 1, add_assoc s] at h2
  have := abs_sub (∑ j ∈ range ℓ, (f (s + (j + 1)) - a) + (f s - a))
    (∑ j ∈ range ℓ, (f (s + (j + 1)) - a))
  rw [add_sub_cancel_left] at this
  exact this.trans (add_le_add h1 h2)

end PhysicsMath.Mathematics
