module

public import PhysicsMath.Mathematics.PartialDeriv

/-!
# Partial derivatives under a change of units

`∂ᵢ (f(a₁x₁, …, aₙxₙ)) = aᵢ (∂ᵢf)(a₁x₁, …, aₙxₙ)`. Pure analysis; no physical assumption is used.

## Main results
- `scaleCoordinates a`, `partialDeriv_comp_scaleCoordinates`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The linear map that multiplies the `i`th coordinate by `a i`. -/
def scaleCoordinates (a : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi fun i => a i • ContinuousLinearMap.proj i

@[simp] theorem scaleCoordinates_apply (a x : Fin d → ℝ) (i : Fin d) :
    scaleCoordinates a x i = a i * x i := rfl

theorem partialDeriv_comp_scaleCoordinates {f : (Fin d → ℝ) → E} (a : Fin d → ℝ) (i : Fin d)
    {x : Fin d → ℝ} (hf : DifferentiableAt ℝ f (scaleCoordinates a x)) :
    partialDeriv i (fun y => f (scaleCoordinates a y)) x
      = a i • partialDeriv i f (scaleCoordinates a x) := by
  have h : scaleCoordinates a (Pi.single i 1) = a i • Pi.single i 1 := by
    funext j
    rw [scaleCoordinates_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j = i
    · rw [hj]
    · rw [Pi.single_eq_of_ne hj, mul_zero, mul_zero]
  unfold partialDeriv
  have d : HasFDerivAt (fun y => f (scaleCoordinates a y))
      ((fderiv ℝ f (scaleCoordinates a x)).comp (scaleCoordinates a)) x :=
    hf.hasFDerivAt.comp x (scaleCoordinates a).hasFDerivAt
  rw [d.fderiv, ContinuousLinearMap.comp_apply, h, map_smul]

end PhysicsMath.Mathematics
