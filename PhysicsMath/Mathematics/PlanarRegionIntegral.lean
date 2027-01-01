module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrals over a region between two graphs

The integral over the pairs `(x, y)` with `x ∈ [a, b]` and `y ∈ [l x, u x]` is the integral over
`x` of the integral over `y`. Pure mathematics; no physical assumption is used.

## Main results
- `setIntegral_eq_intervalIntegral_intervalIntegral`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Set MeasureTheory

/-- **Iterated integral over a region between two graphs**: if `s` consists of the pairs with
`x ∈ [a, b]` and `y ∈ [l x, u x]`, then the integral over `s` is `∫ₐᵇ ∫_{l x}^{u x} f dy dx`. -/
theorem setIntegral_eq_intervalIntegral_intervalIntegral {s : Set (ℝ × ℝ)} {a b : ℝ}
    {l u : ℝ → ℝ} (hab : a ≤ b) (hlu : ∀ x ∈ Icc a b, l x ≤ u x) (hm : MeasurableSet s)
    (hs : ∀ x y, (x, y) ∈ s ↔ x ∈ Icc a b ∧ y ∈ Icc (l x) (u x)) {f : ℝ × ℝ → ℝ}
    (hf : IntegrableOn f s) :
    ∫ p in s, f p = ∫ x in a..b, ∫ y in l x..u x, f (x, y) := by
  have hi : Integrable (s.indicator f) := hf.integrable_indicator hm
  rw [← integral_indicator hm, Measure.volume_eq_prod, integral_prod _ hi,
    intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ Icc a b
  · rw [indicator_of_mem hx, intervalIntegral.integral_of_le (hlu x hx),
      ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ Icc (l x) (u x)
    · simp only [indicator_of_mem hy, indicator_of_mem ((hs x y).2 ⟨hx, hy⟩)]
    · simp only [indicator_of_notMem hy,
        indicator_of_notMem (fun h => hy ((hs x y).1 h).2)]
  · rw [indicator_of_notMem hx]
    refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
    exact indicator_of_notMem (fun h => hx ((hs x y).1 h).1) f

end PhysicsMath.Mathematics
