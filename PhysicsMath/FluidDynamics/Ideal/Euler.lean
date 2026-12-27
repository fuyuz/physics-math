module

public import PhysicsMath.ContinuumMechanics.Foundations.Equations
public import PhysicsMath.FluidDynamics.Ideal.Postulates

/-!
# Euler's equation

For the stress of an ideal fluid, Cauchy's equation of motion is Euler's equation.

## Physical assumptions
- `IsIdealStress` (`Postulates.lean`) and the equation of motion `SolvesMomentum`.

## Main results
- `IsIdealStress.solvesMomentum_iff`: `SolvesMomentum ρ v σ b` ↔
  `ρ (∂_t v_i + v_j ∂_j v_i) = -∂_i p + ρ b_i` with `C¹` `v` and `p`

## References
- L. D. Landau, E. M. Lifshitz, *Fluid Mechanics*, §2
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open scoped Matrix

namespace PhysicsMath.FluidDynamics.Ideal

/-- **Euler's equation** `ρ (∂_t v_i + v_j ∂_j v_i) = -∂_i p + ρ b_i` for a continuously
differentiable velocity and pressure. -/
structure SolvesEuler (ρ : ScalarField) (v : VectorField) (p : ScalarField) (b : VectorField) :
    Prop where
  contDiff_velocity : ContDiff ℝ 1 v
  contDiff_pressure : ContDiff ℝ 1 p
  /-- Mass times acceleration is the force of the pressure and the body force, per volume. -/
  eq : ∀ x i, ρ x * materialDeriv v (fun y => v y i) x
    = -partialDeriv i.succ p x + ρ x * b x i

variable {ρ p : ScalarField} {v b : VectorField} {σ : TensorField}

/-- The component `σ_ij` of the stress of an ideal fluid. -/
theorem IsIdealStress.apply (h : IsIdealStress p σ) (i j : Fin 3) :
    (fun x => σ x i j) = fun x => if i = j then -p x else 0 := by
  funext x
  simp [h x, Matrix.one_apply]

/-- The force per volume of a pressure is minus its gradient. -/
theorem IsIdealStress.tensorDivergence_eq (h : IsIdealStress p σ) (x : Event) (i : Fin 3) :
    tensorDivergence σ x i = -partialDeriv i.succ p x := by
  rw [tensorDivergence, Finset.sum_eq_single i]
  · rw [h.apply]
    simp only [ite_true]
    exact partialDeriv_neg
  · intro j _ hj
    rw [h.apply]
    simp [Ne.symm hj]
  · simp

/-- **Euler's equation**: for the stress of an ideal fluid, Cauchy's equation of motion is
equivalent to `ρ (∂_t v_i + v_j ∂_j v_i) = -∂_i p + ρ b_i`. -/
theorem IsIdealStress.solvesMomentum_iff (h : IsIdealStress p σ) :
    SolvesMomentum ρ v σ b ↔ SolvesEuler ρ v p b := by
  constructor
  · intro hm
    have hp : ContDiff ℝ 1 p := by
      have h00 := hm.contDiff_stress 0 0
      rw [h.apply] at h00
      simpa using h00.neg
    exact ⟨hm.contDiff_velocity, hp, fun x i => by rw [hm.eq x i, h.tensorDivergence_eq]⟩
  · intro he
    refine ⟨he.contDiff_velocity, fun i j => ?_, fun x i => ?_⟩
    · rw [h.apply]
      split
      · exact he.contDiff_pressure.neg
      · exact contDiff_const
    · rw [he.eq x i, h.tensorDivergence_eq]

end PhysicsMath.FluidDynamics.Ideal
