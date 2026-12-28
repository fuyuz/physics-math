module

public import PhysicsMath.ContinuumMechanics.Foundations.AngularMomentum

/-!
# Example: a constant non-symmetric stress

A medium of constant density at rest, without body force, with the constant stress that has a single
component `σ₁₂ = 1`. It satisfies the balance of mass and of momentum, but not of angular momentum:
the balance of angular momentum does not follow from the other two.

## Main results
- `isMassConserved`, `isMomentumBalanced`, `not_isAngularMomentumBalanced`
-/

@[expose] public section

open PhysicsMath.Mathematics

namespace PhysicsMath.ContinuumMechanics.NonSymmetricStress

variable (ρ₀ : ℝ)

/-- The constant density `ρ₀`. -/
def density : ScalarField := fun _ => ρ₀

/-- The medium is at rest. -/
def velocity : VectorField := fun _ => 0

/-- The constant stress with the single component `σ₁₂ = 1`. -/
def stress : TensorField := fun _ => Matrix.single 0 1 1

theorem contDiff_density : ContDiff ℝ 1 (density ρ₀) := contDiff_const

theorem contDiff_velocity : ContDiff ℝ 1 velocity := contDiff_const

theorem contDiff_stress (i j : Fin 3) : ContDiff ℝ 1 fun x => stress x i j := contDiff_const

theorem isMassConserved : IsMassConserved (density ρ₀) velocity :=
  (isMassConserved_iff (contDiff_density ρ₀) contDiff_velocity).2
    ⟨contDiff_density ρ₀, contDiff_velocity, fun x => by
      have hρ : density ρ₀ = fun _ => ρ₀ := rfl
      simp [hρ, velocity, spatialDiv]⟩

theorem isMomentumBalanced : IsMomentumBalanced (density ρ₀) velocity stress 0 := by
  refine (isMomentumBalanced_iff (contDiff_density ρ₀) contDiff_velocity contDiff_stress
    continuous_zero (isMassConserved ρ₀)).2 ⟨contDiff_velocity, contDiff_stress, fun x i => ?_⟩
  simp [materialDeriv, tensorDivergence, velocity, stress]

theorem not_isAngularMomentumBalanced :
    ¬ IsAngularMomentumBalanced (density ρ₀) velocity stress 0 := by
  intro h
  have hsymm := (isAngularMomentumBalanced_iff_isSymm (contDiff_density ρ₀) contDiff_velocity
    contDiff_stress continuous_zero (isMomentumBalanced ρ₀)).1 h 0
  have := hsymm.apply 0 1
  simp [stress] at this

end PhysicsMath.ContinuumMechanics.NonSymmetricStress
