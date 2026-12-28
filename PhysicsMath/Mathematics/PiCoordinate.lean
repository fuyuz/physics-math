module

public import Mathlib.MeasureTheory.Integral.Marginal

/-!
# Integrating one coordinate of a product measure first

For independent and identically distributed variables: the integral may be computed by first
averaging over one of them.

## Main results
- `lintegral_pi_update`
- `lintegral_pi_mul_le`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open MeasureTheory
open scoped ENNReal

variable {V : Type*} [Fintype V] [DecidableEq V] {X : Type*} [MeasurableSpace X]
  {ν : Measure X} [IsProbabilityMeasure ν]

/-- The integral over all coordinates is the integral of the average over the coordinate `x`. -/
theorem lintegral_pi_update (x : V) {h : (V → X) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ ω, h ω ∂Measure.pi (fun _ : V => ν)
      = ∫⁻ ω, ∫⁻ v, h (Function.update ω x v) ∂ν ∂Measure.pi (fun _ : V => ν) := by
  set G : (V → X) → ℝ≥0∞ := fun ω => ∫⁻ v, h (Function.update ω x v) ∂ν with hG
  have hGm : Measurable G :=
    (hh.comp measurable_update').lintegral_prod_right'
  refine lintegral_eq_of_lmarginal_eq {x} hh hGm ?_
  funext ω
  rw [lmarginal_singleton, lmarginal_singleton]
  simp only [Function.update_idem, lintegral_const, measure_univ, mul_one]

/-- If `g` does not depend on the coordinate `x`, and the average of `f` over that coordinate is at
most `c` for all values of the other coordinates, then `∫ f g ≤ c ∫ g`. -/
theorem lintegral_pi_mul_le (x : V) {f g : (V → X) → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) (hgx : ∀ ω v, g (Function.update ω x v) = g ω) {c : ℝ≥0∞}
    (hc : ∀ ω, ∫⁻ v, f (Function.update ω x v) ∂ν ≤ c) :
    ∫⁻ ω, f ω * g ω ∂Measure.pi (fun _ : V => ν)
      ≤ c * ∫⁻ ω, g ω ∂Measure.pi (fun _ : V => ν) := by
  rw [lintegral_pi_update x (h := fun ω => f ω * g ω) (hf.mul hg), ← lintegral_const_mul c hg]
  refine lintegral_mono fun ω => ?_
  have hu : Measurable fun v => f (Function.update ω x v) :=
    hf.comp (measurable_update ω)
  simp only [hgx]
  rw [lintegral_mul_const _ hu]
  exact mul_le_mul_left (hc ω) _

end PhysicsMath.Mathematics
