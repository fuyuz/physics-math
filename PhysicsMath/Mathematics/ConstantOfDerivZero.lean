module

public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Functions with derivative zero

## Main results
- `eq_of_hasDerivAt_zero`: a curve with derivative zero on an open interval is constant on it
-/

@[expose] public section

namespace PhysicsMath.Mathematics

/-- A function with derivative zero at every time of an open interval is constant on it. -/
theorem eq_of_hasDerivAt_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s) (hf : ∀ t ∈ s, HasDerivAt f 0 t)
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ s) (h₂ : t₂ ∈ s) : f t₁ = f t₂ :=
  hs.is_const_of_deriv_eq_zero hs'
    (fun t ht => (hf t ht).differentiableAt.differentiableWithinAt) (fun t ht => (hf t ht).deriv)
    h₁ h₂

end PhysicsMath.Mathematics
