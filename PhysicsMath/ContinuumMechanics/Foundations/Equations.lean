module

public import PhysicsMath.ContinuumMechanics.Foundations.Basic

/-!
# The differential equations of a continuous medium

Definitions only. These equations are not postulates: for smooth fields they are equivalent to the
integral balance laws of `Postulates.lean`.

## Main definitions
- `SolvesContinuity ρ v`: the continuity equation `∂_t ρ + ∂_j (ρ v_j) = 0`
- `SolvesMomentum ρ v σ b`: Cauchy's equation of motion
  `ρ (∂_t v_i + v_j ∂_j v_i) = ∂_j σ_ij + ρ b_i`

## References
- L. D. Landau, E. M. Lifshitz, *Fluid Mechanics*, §1, §2, §15
- M. E. Gurtin, *An Introduction to Continuum Mechanics*, Ch. V
-/

@[expose] public section

open PhysicsMath.Mathematics

namespace PhysicsMath.ContinuumMechanics

/-- The **continuity equation** `∂_t ρ + ∂_j (ρ v_j) = 0` for a continuously differentiable density
and velocity. -/
structure SolvesContinuity (ρ : ScalarField) (v : VectorField) : Prop where
  contDiff_density : ContDiff ℝ 1 ρ
  contDiff_velocity : ContDiff ℝ 1 v
  /-- `∂_t ρ + ∂_j (ρ v_j) = 0` at every event. -/
  eq : ∀ x, partialDeriv 0 ρ x + divergence (fun y j => ρ y * v y j) x = 0

/-- **Cauchy's equation of motion** `ρ (∂_t v_i + v_j ∂_j v_i) = ∂_j σ_ij + ρ b_i` for a continuously
differentiable velocity and stress. -/
structure SolvesMomentum (ρ : ScalarField) (v : VectorField) (σ : TensorField) (b : VectorField) :
    Prop where
  contDiff_velocity : ContDiff ℝ 1 v
  contDiff_stress : ∀ i j, ContDiff ℝ 1 fun x => σ x i j
  /-- Mass times acceleration is the force, per volume, at every event. -/
  eq : ∀ x i, ρ x * materialDeriv v (fun y => v y i) x = tensorDivergence σ x i + ρ x * b x i

end PhysicsMath.ContinuumMechanics
