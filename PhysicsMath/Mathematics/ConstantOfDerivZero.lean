module

public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Functions with derivative zero

## Main results
- `eq_of_hasDerivAt_zero`: a curve with derivative zero on an open interval is constant on it
- `eq_of_hasDerivAt_zero_prod`: the same for a function of two variables on a product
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

/-- A function of two variables on a product of open intervals is constant if its derivative in the
second variable vanishes everywhere, and that in the first one on one line. -/
theorem eq_of_hasDerivAt_zero_prod {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → ℝ → F} {I J : Set ℝ} (hI : IsOpen I) (hI' : IsPreconnected I) (hJ : IsOpen J)
    (hJ' : IsPreconnected J) {t₀ r₀ : ℝ} (ht₀ : t₀ ∈ I) (hr₀ : r₀ ∈ J)
    (h₁ : ∀ t ∈ I, HasDerivAt (fun s => f s r₀) 0 t)
    (h₂ : ∀ t ∈ I, ∀ r ∈ J, HasDerivAt (f t) 0 r) {t r : ℝ} (ht : t ∈ I) (hr : r ∈ J) :
    f t r = f t₀ r₀ :=
  (eq_of_hasDerivAt_zero hJ hJ' (h₂ t ht) hr hr₀).trans
    (eq_of_hasDerivAt_zero hI hI' (f := fun s => f s r₀) h₁ ht ht₀)

end PhysicsMath.Mathematics
