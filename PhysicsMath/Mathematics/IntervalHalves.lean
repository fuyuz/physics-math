module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Integrals of functions glued on the two halves of the unit interval

A function on `[0, 1]` made of two copies, compressed to the halves, as it arises from a map that
doubles the coordinate. Pure mathematics; no physical assumption is used.

## Main results
- `intervalIntegral_ite_halves`: its integral is the mean of the two integrals
-/

@[expose] public section

namespace PhysicsMath.Mathematics

/-- The integral over the unit interval of a function glued from two compressed copies. -/
theorem intervalIntegral_ite_halves {a b : ℝ → ℝ}
    (ha : IntervalIntegrable a MeasureTheory.volume 0 1)
    (hb : IntervalIntegrable b MeasureTheory.volume 0 1) :
    IntervalIntegrable (fun y => if y < 1 / 2 then a (2 * y) else b (2 * y - 1))
        MeasureTheory.volume 0 1
      ∧ ∫ y in (0 : ℝ)..1, (if y < 1 / 2 then a (2 * y) else b (2 * y - 1))
        = ((∫ y in (0 : ℝ)..1, a y) + ∫ y in (0 : ℝ)..1, b y) / 2 := by
  set f : ℝ → ℝ := fun y => if y < 1 / 2 then a (2 * y) else b (2 * y - 1) with hf
  have hne : ∀ᵐ y : ℝ, y ≠ 1 / 2 := MeasureTheory.volume.ae_ne _
  have eL : ∀ᵐ y : ℝ, y ∈ Set.uIoc 0 (1 / 2 : ℝ) → a (2 * y) = f y := by
    refine hne.mono fun y hy hmem => ?_
    rw [Set.uIoc_of_le (by norm_num)] at hmem
    simp only [hf, lt_of_le_of_ne hmem.2 hy, ite_true]
  have eR : ∀ᵐ y : ℝ, y ∈ Set.uIoc (1 / 2 : ℝ) 1 → b (2 * y - 1) = f y := by
    refine Filter.Eventually.of_forall fun y hmem => ?_
    rw [Set.uIoc_of_le (by norm_num)] at hmem
    simp only [hf, not_lt.2 hmem.1.le, ite_false]
  have iL : IntervalIntegrable (fun y => a (2 * y)) MeasureTheory.volume 0 (1 / 2) := by
    have := ha.comp_mul_left (c := 2)
    rwa [zero_div] at this
  have iR : IntervalIntegrable (fun y => b (2 * y - 1)) MeasureTheory.volume (1 / 2) 1 := by
    have := (hb.comp_sub_right 1).comp_mul_left (c := 2)
    rwa [zero_add, one_add_one_eq_two, div_self (two_ne_zero' ℝ)] at this
  have fL : IntervalIntegrable f MeasureTheory.volume 0 (1 / 2) :=
    iL.congr_ae ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).2 eL)
  have fR : IntervalIntegrable f MeasureTheory.volume (1 / 2) 1 :=
    iR.congr_ae ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).2 eR)
  refine ⟨fL.trans fR, ?_⟩
  have hL : ∫ y in (0 : ℝ)..1 / 2, a (2 * y) = (∫ y in (0 : ℝ)..1, a y) / 2 := by
    rw [intervalIntegral.integral_comp_mul_left a two_ne_zero, mul_zero,
      mul_one_div_cancel (two_ne_zero' ℝ), smul_eq_mul, inv_mul_eq_div]
  have hR : ∫ y in (1 / 2 : ℝ)..1, b (2 * y - 1) = (∫ y in (0 : ℝ)..1, b y) / 2 := by
    rw [intervalIntegral.integral_comp_mul_sub b two_ne_zero, mul_one_div_cancel (two_ne_zero' ℝ),
      mul_one, sub_self, smul_eq_mul, inv_mul_eq_div]
    norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals fL fR,
    ← intervalIntegral.integral_congr_ae eL, ← intervalIntegral.integral_congr_ae eR, hL, hR,
    add_div]

end PhysicsMath.Mathematics
