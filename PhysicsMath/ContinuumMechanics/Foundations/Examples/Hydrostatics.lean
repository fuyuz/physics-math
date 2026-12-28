module

public import PhysicsMath.ContinuumMechanics.Foundations.AngularMomentum

/-!
# Example: a medium at rest under gravity

A medium of constant density `ρ₀` at rest, in the gravitational field `b = (0, 0, -g)`, with the
hydrostatic pressure `p₀ - ρ₀ g x₃`. It satisfies the three balance laws, so they are consistent.
The pressure is negative high enough up: the medium fills all of space.

## Main results
- `isMassConserved`, `isMomentumBalanced`, `isAngularMomentumBalanced`

## References
- L. D. Landau, E. M. Lifshitz, *Fluid Mechanics*, §3
-/

@[expose] public section

open PhysicsMath.Mathematics

namespace PhysicsMath.ContinuumMechanics.Hydrostatics

variable (ρ₀ g p₀ : ℝ)

/-- The constant density `ρ₀`. -/
def density : ScalarField := fun _ => ρ₀

/-- The medium is at rest. -/
def velocity : VectorField := fun _ => 0

/-- The acceleration of free fall `(0, 0, -g)`. -/
def bodyForce : VectorField := fun _ => ![0, 0, -g]

/-- The stress `-(p₀ - ρ₀ g x₃) δ_ij` of the hydrostatic pressure. The height `x₃` is `x 3`, because
`x 0` is the time. -/
def stress : TensorField := fun x => (-(p₀ - ρ₀ * g * x 3)) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

theorem contDiff_density : ContDiff ℝ 1 (density ρ₀) := contDiff_const

theorem contDiff_velocity : ContDiff ℝ 1 velocity := contDiff_const

theorem contDiff_stress (i j : Fin 3) : ContDiff ℝ 1 fun x => stress ρ₀ g p₀ x i j := by
  simp only [stress, Matrix.smul_apply, smul_eq_mul]
  exact ((contDiff_const.sub
    (contDiff_const.mul (contDiff_pi.1 (contDiff_id (E := Event)) 3))).neg).mul contDiff_const

theorem continuous_bodyForce : Continuous (bodyForce g) := continuous_const

/-- The derivative of the stress: `∂_k σ_ij = ρ₀ g δ_k3 δ_ij`. -/
theorem partialDeriv_stress (i j k : Fin 3) (x : Event) :
    partialDeriv k.succ (fun y => stress ρ₀ g p₀ y i j) x
      = ρ₀ * g * (Pi.single k.succ 1 : Event) 3 * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  have h : (fun y => stress ρ₀ g p₀ y i j)
      = fun y => (ρ₀ * g * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) * y 3
        + -p₀ * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    funext y
    simp only [stress, Matrix.smul_apply, smul_eq_mul]
    ring
  have d : DifferentiableAt ℝ (fun y : Event => y 3) x := differentiableAt_apply 3 x
  rw [h, partialDeriv_add (d.const_mul _) (differentiableAt_const _), partialDeriv_const_mul _ d,
    partialDeriv_coord, partialDeriv_const]
  ring

theorem isMassConserved : IsMassConserved (density ρ₀) velocity :=
  (isMassConserved_iff (contDiff_density ρ₀) contDiff_velocity).2
    ⟨contDiff_density ρ₀, contDiff_velocity, fun x => by
      have hρ : density ρ₀ = fun _ => ρ₀ := rfl
      simp [hρ, velocity, spatialDiv]⟩

theorem isMomentumBalanced :
    IsMomentumBalanced (density ρ₀) velocity (stress ρ₀ g p₀) (bodyForce g) := by
  refine (isMomentumBalanced_iff (contDiff_density ρ₀) contDiff_velocity
    (contDiff_stress ρ₀ g p₀) (continuous_bodyForce g) (isMassConserved ρ₀)).2
    ⟨contDiff_velocity, contDiff_stress ρ₀ g p₀, fun x i => ?_⟩
  have h3 : (3 : Fin 4) = Fin.succ (2 : Fin 3) := rfl
  simp only [materialDeriv, tensorDivergence, partialDeriv_stress, h3]
  fin_cases i <;>
    simp [density, velocity, bodyForce, Fin.sum_univ_three, Pi.single_apply, Fin.ext_iff,
      Matrix.one_apply]

theorem isAngularMomentumBalanced :
    IsAngularMomentumBalanced (density ρ₀) velocity (stress ρ₀ g p₀) (bodyForce g) :=
  (isAngularMomentumBalanced_iff_isSymm (contDiff_density ρ₀) contDiff_velocity
    (contDiff_stress ρ₀ g p₀) (continuous_bodyForce g) (isMomentumBalanced ρ₀ g p₀)).2
    fun _ => Matrix.isSymm_one.smul _

end PhysicsMath.ContinuumMechanics.Hydrostatics
