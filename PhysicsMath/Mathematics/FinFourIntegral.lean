module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Integrals over `ℝ⁴` as integrals over `ℝ × ℝ³`

Splitting off the first coordinate of `ℝ⁴` preserves the Lebesgue measure.

## Main results
- `integral_fin_four_eq_prod`, `integrable_fin_four_iff`
-/

@[expose] public section

open MeasureTheory

namespace PhysicsMath.Mathematics

/-- The integral over `ℝ⁴` is the integral over `ℝ × ℝ³`. -/
theorem integral_fin_four_eq_prod (f : (Fin 4 → ℝ) → ℝ) :
    ∫ y, f y = ∫ p : ℝ × (Fin 3 → ℝ), f (Fin.cons p.1 p.2) := by
  have hm := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm
  rw [← hm.integral_comp' f]
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

/-- Integrability on `ℝ⁴` is integrability on `ℝ × ℝ³`. -/
theorem integrable_fin_four_iff (f : (Fin 4 → ℝ) → ℝ) :
    Integrable f ↔ Integrable fun p : ℝ × (Fin 3 → ℝ) => f (Fin.cons p.1 p.2) := by
  have hm := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm
  rw [← hm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  simp [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

end PhysicsMath.Mathematics
