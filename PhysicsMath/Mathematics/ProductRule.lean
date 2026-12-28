module

public import PhysicsMath.Mathematics.PartialDeriv

/-!
# Partial derivatives of products and of coordinates

Pure analysis; no physical assumption is used.

## Main results
- `partialDeriv_mul`: the product rule
- `partialDeriv_coord`: `∂_i x_j = δ_ij`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

variable {d : ℕ} {x : Fin d → ℝ} {i : Fin d}

/-- The product rule `∂_i (f g) = (∂_i f) g + f ∂_i g`. -/
theorem partialDeriv_mul {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    {f g : (Fin d → ℝ) → A} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y => f y * g y) x
      = partialDeriv i f x * g x + f x * partialDeriv i g x := by
  simp only [partialDeriv, fderiv_fun_mul hf hg, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- `∂_i x_j = δ_ij`. -/
theorem partialDeriv_coord (i j : Fin d) (x : Fin d → ℝ) :
    partialDeriv i (fun y => y j) x = (Pi.single i 1 : Fin d → ℝ) j := by
  rw [partialDeriv, (hasFDerivAt_apply j x).fderiv]
  rfl

end PhysicsMath.Mathematics
