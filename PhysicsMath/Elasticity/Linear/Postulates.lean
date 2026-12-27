module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PhysicsMath.Elasticity.Linear.Basic

/-!
# Postulates of linear elasticity

The principle of stationary action, and three assumptions on the strain energy `W` as separate
predicates. No assumption is an `axiom`; each theorem lists the ones it uses.

## Physical assumptions
- **Stationary action** (`IsStationary`): the displacement realized in nature makes the action
  `∫ (½ ρ |∂_t u|² - W (∇u) + ρ b · u) d⁴x` stationary under variations of compact support. That
  integral need not converge, so the principle is stated through the change of the action.
- **The energy is local and depends on the first derivatives only**: `W` is a function of `∇u` at
  the same point. This is built into the type of `W`.
- **Small deformations of a stress-free body** (`IsQuadraticEnergy`): `W` is a quadratic form in
  `∇u`. A constant term would not matter, a linear term would be a stress in the undeformed state,
  and higher terms are neglected.
- **Invariance under infinitesimal rotations** (`IsRotationFree`): turning the body as a whole by a
  small angle, which adds an antisymmetric matrix to `∇u`, costs no energy.
- **Isotropy** (`IsIsotropicEnergy`): the material has no preferred direction.

The reference density `ρ` is a constant of the system (physically `ρ > 0`), and the body force `b`,
given per mass, is an input.

## Not covered
- Boundaries, large deformations, dissipation and temperature.

## Main definitions
- `IsStationary ρ W b u`, `IsQuadraticEnergy W`, `IsRotationFree W`, `IsIsotropicEnergy W`

## References
- L. D. Landau, E. M. Lifshitz, *Theory of Elasticity*, §2, §4, §22
-/

@[expose] public section

open MeasureTheory PhysicsMath.ContinuumMechanics
open scoped ContDiff Matrix

namespace PhysicsMath.Elasticity.Linear

/-- **Principle of stationary action**: the displacement `u` makes the action of the body with
density `ρ`, strain energy `W` and body force `b` stationary. That is, for every smooth compactly
supported variation `η`, the derivative of `ε ↦ ∫ (ℒ(u + ε η) - ℒ(u)) d⁴x` at `ε = 0` is zero.

The regularity assumptions are that `u` is twice continuously differentiable and `b` is
continuous. For a continuous `W`, such as a quadratic form, they make the integrand integrable; the
Lean integral of a non-integrable function is zero. -/
structure IsStationary (ρ : ℝ) (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ) (b u : VectorField) :
    Prop where
  contDiff : ContDiff ℝ 2 u
  continuous_bodyForce : Continuous b
  /-- The first variation of the action vanishes. -/
  stationary : ∀ η : VectorField, ContDiff ℝ ∞ η → HasCompactSupport η →
    HasDerivAt
      (fun ε : ℝ => ∫ x, (lagrangianDensity ρ W b (u + ε • η) x - lagrangianDensity ρ W b u x))
      0 0

/-- **Small deformations of a body that is free of stress when undeformed**: the strain energy is a
quadratic form, `W G = B G G` for a bilinear `B`. -/
def IsQuadraticEnergy (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ) : Prop :=
  ∃ B : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] ℝ, ∀ G, W G = B G G

/-- **Invariance under infinitesimal rotations**: adding an antisymmetric matrix to the
displacement gradient does not change the energy. -/
def IsRotationFree (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ) : Prop :=
  ∀ G A : Matrix (Fin 3) (Fin 3) ℝ, Aᵀ = -A → W (G + A) = W G

/-- **Isotropy**: rotating the displacement gradient does not change the energy. Only rotations are
used, not reflections. -/
def IsIsotropicEnergy (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ) : Prop :=
  ∀ R : Matrix (Fin 3) (Fin 3) ℝ, Rᵀ * R = 1 → R.det = 1 → ∀ G, W (R * G * Rᵀ) = W G

end PhysicsMath.Elasticity.Linear
