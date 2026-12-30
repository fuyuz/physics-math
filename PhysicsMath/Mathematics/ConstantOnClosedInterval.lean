module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Functions with zero derivative inside a closed interval

A function that is continuous on `[a, b]` and has zero derivative inside takes the same value at
all points of `[a, b]`, the ends included. Pure mathematics.

## Main results
- `eq_left_of_hasDerivAt_zero`
-/

@[expose] public section

open Set

namespace PhysicsMath.Mathematics

/-- A function that is continuous on `[a, b]` with zero derivative inside is constant there. -/
theorem eq_left_of_hasDerivAt_zero {f : ℝ → ℝ} {a b x : ℝ} (hf : ContinuousOn f (Icc a b))
    (hd : ∀ y ∈ Ioo a b, HasDerivAt f 0 y) (hx : x ∈ Icc a b) : f x = f a := by
  rcases hx.1.eq_or_lt with rfl | hax
  · rfl
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hax
    (hf.mono (Icc_subset_Icc_right hx.2)) fun y hy => hd y ⟨hy.1, hy.2.trans_le hx.2⟩
  rw [eq_comm, div_eq_zero_iff] at hc
  rcases hc with hc | hc
  · exact sub_eq_zero.1 hc
  · exact absurd (sub_eq_zero.1 hc) hax.ne'

end PhysicsMath.Mathematics
