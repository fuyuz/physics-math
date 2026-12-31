module

public import PhysicsMath.PlasmaPhysics.Magnetohydrodynamics.Basic

/-!
# The induction equation with a resistance

In a conductor with resistance that moves with the velocity `v`, Ohm's law `E = -v × B + η j` and
the laws of Faraday and Ampère (without the displacement current) give
`∂_t B = ∇ × (v × B) + η ΔB`, with the magnetic diffusivity `η`. A **dynamo** is a flow in which
a magnetic field keeps up or grows although `η > 0`.

## Physical assumptions
The equation describes a system (`SolvesResistiveInduction`); it is not a postulate. It is an
approximation for slow conductors with a constant scalar resistivity, and the velocity is given:
the force of the field on the flow is neglected (the kinematic dynamo problem).

## Main definitions
- `SolvesResistiveInduction`

## Main results
- `SolvesInduction.solvesResistiveInduction`: without resistance it is the induction equation of
  ideal magnetohydrodynamics

## References
- T. G. Cowling, *The Magnetic Field of Sunspots*, Mon. Not. R. Astron. Soc. **94**, 39 (1933)
-/

@[expose] public section

open Matrix PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open scoped ContDiff

namespace PhysicsMath.PlasmaPhysics

/-- The **induction equation with resistance**, `∂_t B = ∇ × (v × B) + η ΔB`, of a conductor with
the velocity `v` and the magnetic diffusivity `η`. -/
structure SolvesResistiveInduction (η : ℝ) (v B : VectorField) : Prop where
  contDiff_velocity : ContDiff ℝ 1 v
  contDiff_field : ContDiff ℝ 2 B
  /-- The field is carried and stretched by the flow and diffuses. -/
  eq : ∀ x i, partialDeriv 0 (fun y => B y i) x
    = spatialCurl (fun y => v y ⨯₃ B y) x i + η * spatialLaplacian (fun y => B y i) x

/-- A twice differentiable solution of the ideal induction equation solves the equation with
`η = 0`. -/
theorem SolvesInduction.solvesResistiveInduction {v B : VectorField} (h : SolvesInduction v B)
    (hB : ContDiff ℝ 2 B) : SolvesResistiveInduction 0 v B :=
  ⟨h.contDiff_velocity, hB, fun x i => by rw [h.eq x i, zero_mul, add_zero]⟩

end PhysicsMath.PlasmaPhysics
