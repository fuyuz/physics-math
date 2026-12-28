module

public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.Mathematics.PartialDeriv

/-!
# Partial derivatives along coordinate lines

Pure analysis; no physical assumption is used.

## Main results
- `hasDerivAt_comp_update`: `∂_i F` is the derivative of `F` along the coordinate line
- `partialDeriv_eq_zero_of_comp_update`: `∂_i F = 0` if `F` is constant on that line
- `partialDeriv_exp`: the chain rule for the exponential
-/

@[expose] public section

namespace PhysicsMath.Mathematics

variable {d : ℕ} {F : (Fin d → ℝ) → ℝ} {y : Fin d → ℝ}

/-- The partial derivative is the derivative along the coordinate line through the point. -/
theorem hasDerivAt_comp_update (hF : DifferentiableAt ℝ F y) (i : Fin d) :
    HasDerivAt (fun s => F (Function.update y i s)) (partialDeriv i F y) (y i) := by
  have h : HasFDerivAt F (fderiv ℝ F y) (Function.update y i (y i)) := by
    rw [Function.update_eq_self]
    exact hF.hasFDerivAt
  exact h.comp_hasDerivAt (y i) (hasDerivAt_update y i (y i))

/-- A function that does not change along the coordinate line has no partial derivative there. -/
theorem partialDeriv_eq_zero_of_comp_update (hF : DifferentiableAt ℝ F y) (i : Fin d)
    (h : ∀ s, F (Function.update y i s) = F y) : partialDeriv i F y = 0 := by
  have h1 := hasDerivAt_comp_update hF i
  rw [funext h] at h1
  exact h1.unique (hasDerivAt_const _ _)

/-- `∂_i e^F = e^F ∂_i F`. -/
theorem partialDeriv_exp (hF : DifferentiableAt ℝ F y) (i : Fin d) :
    partialDeriv i (fun z => Real.exp (F z)) y = Real.exp (F y) * partialDeriv i F y := by
  rw [partialDeriv, hF.hasFDerivAt.exp.fderiv]
  simp [partialDeriv]

end PhysicsMath.Mathematics
