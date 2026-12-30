module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# An integral of a function symmetric under a reflection

## Main results
- `integral_eq_two_mul_of_reflect`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open MeasureTheory

/-- A function that is the sum of `G` and of its reflection `k ↦ G (-q - k)` has twice the integral
of `G`. -/
theorem integral_eq_two_mul_of_reflect {g G : ℝ → ℝ} (q : ℝ) (hG : Integrable G)
    (h : ∀ᵐ k, g k = G k + G (-q - k)) : Integrable g ∧ ∫ k, g k = 2 * ∫ k, G k := by
  have hG' : Integrable fun k => G (-q - k) := hG.comp_sub_left (-q)
  refine ⟨(hG.add hG').congr (h.mono fun k hk => hk.symm), ?_⟩
  rw [integral_congr_ae h, integral_add hG hG', integral_sub_left_eq_self G volume (-q), two_mul]

end PhysicsMath.Mathematics
