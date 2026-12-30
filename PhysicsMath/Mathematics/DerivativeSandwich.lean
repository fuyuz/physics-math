module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A function whose derivative lies between zero and the derivative of another

If `g 0 = B 0 = 0` and `0 ≤ g' ≤ B'` on `(0, ∞)`, then `0 ≤ g ≤ B` on `[0, ∞)`.

## Main results
- `mem_Icc_of_hasDerivAt`
-/

@[expose] public section

open Set

namespace PhysicsMath.Mathematics

/-- `g` increases and `B - g` increases. -/
theorem mem_Icc_of_hasDerivAt {g g' B B' : ℝ → ℝ} (hg : ∀ t, 0 ≤ t → HasDerivAt g (g' t) t)
    (hB : ∀ t, 0 ≤ t → HasDerivAt B (B' t) t) (hg0 : g 0 = 0) (hB0 : B 0 = 0)
    (h : ∀ t, 0 < t → g' t ∈ Icc 0 (B' t)) {z : ℝ} (hz : 0 ≤ z) : g z ∈ Icc 0 (B z) := by
  have hmono : ∀ f f' : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivAt f (f' t) t) → (∀ t, 0 < t → 0 ≤ f' t) →
      f 0 ≤ f z := fun f f' hf hf' => by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Ici 0)
      (fun t ht => (hf t ht).continuousAt.continuousWithinAt) (fun t ht => ?_)
      (fun t ht => ?_) self_mem_Ici hz hz
    · rw [interior_Ici] at ht ⊢
      exact (hf t (mem_Ioi.1 ht).le).hasDerivWithinAt
    · rw [interior_Ici] at ht
      exact hf' t ht
  have h1 := hmono g g' hg fun t ht => (h t ht).1
  have h2 := hmono (B - g) (B' - g') (fun t ht => (hB t ht).sub (hg t ht))
    fun t ht => sub_nonneg.2 (h t ht).2
  simp only [Pi.sub_apply, hg0, hB0, sub_self] at h1 h2
  exact ⟨h1, sub_nonneg.1 h2⟩

end PhysicsMath.Mathematics
