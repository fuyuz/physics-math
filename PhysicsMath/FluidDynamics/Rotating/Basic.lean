module

public import PhysicsMath.ContinuumMechanics.Foundations.Basic

/-!
# The Coriolis acceleration

In a frame that rotates with the constant angular velocity `Ω` about the third axis, the vertical,
a fluid feels the acceleration `−2Ω e₃ × u`. `f = 2Ω` is the **Coriolis parameter**. Definitions
only; no physical assumption is used. `Frame.lean` derives the equations of the rotating frame.

## Main definitions
- `coriolis Ω u`: the field `2Ω e₃ × u`
- `streamVelocity ψ`: the horizontal velocity `(−∂₂ψ, ∂₁ψ, 0)` of the stream function `ψ`

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §39
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics

namespace PhysicsMath.FluidDynamics.Rotating

/-- The field `2Ω e₃ × u = (−2Ω u₂, 2Ω u₁, 0)`. The **Coriolis acceleration** in the rotating
frame is its negative. -/
def coriolis (Ω : ℝ) (u : VectorField) : VectorField :=
  fun x => ![-(2 * Ω * u x 1), 2 * Ω * u x 0, 0]

/-- The horizontal velocity `(−∂₂ψ, ∂₁ψ, 0)` with the **stream function** `ψ`. -/
noncomputable def streamVelocity (ψ : ScalarField) : VectorField :=
  fun x => ![-partialDeriv 2 ψ x, partialDeriv 1 ψ x, 0]

/-- A flow with a stream function has no divergence. -/
theorem spatialDiv_streamVelocity {ψ : ScalarField} (hψ : ContDiff ℝ 2 ψ) (x : Event) :
    spatialDiv (streamVelocity ψ) x = 0 := by
  have h1 : (fun y => streamVelocity ψ y 0) = fun y => -partialDeriv 2 ψ y := rfl
  have h2 : (fun y => streamVelocity ψ y 1) = fun y => partialDeriv 1 ψ y := rfl
  have h3 : (fun y => streamVelocity ψ y 2) = fun _ => 0 := rfl
  simp only [spatialDiv, Fin.sum_univ_three, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.reduceSucc, h1, h2, h3, partialDeriv_neg, partialDeriv_const, partialDeriv_comm hψ 1 2,
    neg_add_cancel, add_zero]

theorem contDiff_streamVelocity {ψ : ScalarField} {n : WithTop ℕ∞} (hψ : ContDiff ℝ (n + 1) ψ) :
    ContDiff ℝ n (streamVelocity ψ) := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact (contDiff_partialDeriv hψ).neg
  · exact contDiff_partialDeriv hψ
  · exact contDiff_const

end PhysicsMath.FluidDynamics.Rotating
