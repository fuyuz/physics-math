module

public import PhysicsMath.ContinuumMechanics.Foundations.AngularMomentum
public import PhysicsMath.FluidDynamics.Ideal.Euler

/-!
# Euler's equation from the balance laws

## Physical assumptions
- The balance of mass, momentum and angular momentum in every box
  (`ContinuumMechanics/Foundations/Postulates.lean`).
- `IsIdealStress` (`Postulates.lean`): the stress is only a pressure.

## Main results
- `IsIdealStress.balanceLaws_iff`: for smooth fields, the three balance laws hold if and only if
  the continuity equation and Euler's equation do

## References
- L. D. Landau, E. M. Lifshitz, *Fluid Mechanics*, §1, §2
-/

@[expose] public section

namespace PhysicsMath.FluidDynamics.Ideal

open PhysicsMath.ContinuumMechanics

variable {ρ p : ScalarField} {v b : VectorField} {σ : TensorField}

/-- **Euler's equation from the balance laws**: in an ideal fluid with smooth fields, mass, momentum
and angular momentum are balanced in every box if and only if the continuity equation and Euler's
equation hold. The balance of angular momentum adds no condition, because a pressure is a symmetric
stress. -/
theorem IsIdealStress.balanceLaws_iff (h : IsIdealStress p σ) (hρ : ContDiff ℝ 1 ρ)
    (hv : ContDiff ℝ 1 v) (hp : ContDiff ℝ 1 p) (hb : Continuous b) :
    IsMassConserved ρ v ∧ IsMomentumBalanced ρ v σ b ∧ IsAngularMomentumBalanced ρ v σ b
      ↔ SolvesContinuity ρ v ∧ SolvesEuler ρ v p b := by
  have hσ : ∀ i j, ContDiff ℝ 1 fun x => σ x i j := fun i j => by
    rw [h.apply i j]
    split
    · exact hp.neg
    · exact contDiff_const
  rw [isMassConserved_iff hρ hv, ← h.solvesMomentum_iff]
  constructor
  · rintro ⟨hc, hm, -⟩
    exact ⟨hc, (isMomentumBalanced_iff hρ hv hσ hb ((isMassConserved_iff hρ hv).2 hc)).1 hm⟩
  · rintro ⟨hc, hm⟩
    have hm' := (isMomentumBalanced_iff hρ hv hσ hb ((isMassConserved_iff hρ hv).2 hc)).2 hm
    refine ⟨hc, hm', (isAngularMomentumBalanced_iff_isSymm hρ hv hσ hb hm').2 fun x => ?_⟩
    rw [h x]
    exact Matrix.isSymm_one.smul _

end PhysicsMath.FluidDynamics.Ideal
