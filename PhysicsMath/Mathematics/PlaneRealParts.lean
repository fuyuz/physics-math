module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import PhysicsMath.Mathematics.PartialDeriv

/-!
# Real parts of holomorphic functions on the plane of pairs

The plane `Fin 2 → ℝ` with the complex coordinate `z = y₀ + i y₁`: the partial derivatives of
`Re f(z)` for a holomorphic `f`. Pure analysis; no physical assumption.

## Main definitions
- `planeCoord`
- `circlePoint r θ`: the point at the distance `r` in the direction `θ`

## Main results
- `partialDeriv_re_planeCoord`: `∂₀ Re f = Re f'` and `∂₁ Re f = Re (i f')`
-/

@[expose] public section

open Complex

namespace PhysicsMath.Mathematics

/-- The complex coordinate `y₀ + i y₁` of a point of the plane. -/
noncomputable def planeCoord : (Fin 2 → ℝ) →L[ℝ] ℂ :=
  ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0)
    + I • ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)

theorem planeCoord_apply (y : Fin 2 → ℝ) : planeCoord y = y 0 + I * y 1 := by
  simp [planeCoord]

/-- The point at the distance `r` from the origin in the direction `θ`. -/
noncomputable def circlePoint (r θ : ℝ) : Fin 2 → ℝ := ![r * Real.cos θ, r * Real.sin θ]

theorem planeCoord_circlePoint (r θ : ℝ) : planeCoord (circlePoint r θ) = r * exp (I * θ) := by
  rw [planeCoord_apply, mul_comm I (θ : ℂ), exp_mul_I]
  simp [circlePoint]
  ring

theorem circlePoint_add_pi (r θ : ℝ) : circlePoint r (θ + Real.pi) = -circlePoint r θ := by
  ext j
  fin_cases j <;> simp [circlePoint]

/-- `∂₀ Re f(z) = Re f'(z)` and `∂₁ Re f(z) = Re (i f'(z))`. -/
theorem partialDeriv_re_planeCoord {f : ℂ → ℂ} {f' : ℂ} {y : Fin 2 → ℝ}
    (hf : HasDerivAt f f' (planeCoord y)) :
    DifferentiableAt ℝ (fun y => (f (planeCoord y)).re) y ∧
      partialDeriv 0 (fun y => (f (planeCoord y)).re) y = f'.re ∧
      partialDeriv 1 (fun y => (f (planeCoord y)).re) y = (I * f').re := by
  have h := reCLM.hasFDerivAt.comp y
    ((hf.hasFDerivAt.restrictScalars ℝ).comp y planeCoord.hasFDerivAt)
  have h' : HasFDerivAt (fun y => (f (planeCoord y)).re) _ y := h
  refine ⟨h'.differentiableAt, ?_, ?_⟩ <;>
    rw [partialDeriv, h'.fderiv] <;>
    simp [planeCoord_apply]

end PhysicsMath.Mathematics
