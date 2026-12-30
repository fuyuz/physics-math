module

public import Mathlib.Analysis.Complex.Basic
public import PhysicsMath.Mathematics.PartialDeriv
public import PhysicsMath.Mathematics.PseudoRiemannian.Metric

/-!
# The wave operator of a metric in coordinates

`□Φ = |det g|^{-1/2} ∂_a (|det g|^{1/2} g^{ab} ∂_b Φ)` for a complex function `Φ`.

## Main definitions
- `dAlembertian`
-/

@[expose] public section

namespace PhysicsMath.Mathematics.PseudoRiemannian

variable {n : ℕ}

/-- The d'Alembert operator `□Φ` of the metric `g` at the point `x`. It has its usual meaning
where `Φ` is twice differentiable. -/
noncomputable def dAlembertian (g : ChartMetric n) (Φ : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) : ℂ :=
  (√|(g.toFun x).det|)⁻¹ • ∑ a, partialDeriv a
    (fun z => √|(g.toFun z).det| • ∑ b, g.inverse z a b • partialDeriv b Φ z) x

end PhysicsMath.Mathematics.PseudoRiemannian
