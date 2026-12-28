module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import PhysicsMath.ContinuumMechanics.Foundations.Basic

/-!
# Postulates of continuum mechanics

The assumptions that elastic bodies and fluids share, as separate predicates. No assumption is an
`axiom`; each theorem lists the ones it uses.

## Physical assumptions
- **Continuum**: matter is described by fields (`ScalarField`, `VectorField`, `TensorField`), and
  the forces between neighbouring parts by a stress tensor `σ`. Both are built into the types. That
  the force on a surface depends linearly on its normal, and so is given by a tensor, can itself be
  derived from the balance of momentum (Cauchy's theorem); this is **not** done here.
- **Conservation of mass** (`IsMassConserved`).
- **Balance of momentum** (`IsMomentumBalanced`): Newton's second law for the matter in every box.
  Momentum changes by the flow of matter, by the stress on the surface and by the body force.
- **Balance of angular momentum** (`IsAngularMomentumBalanced`): the same for the moment of
  momentum. It is assumed that matter has no internal angular momentum and that no torques act other
  than those of the stress and of the body force.
- **Isotropy** (`IsIsotropicResponse`): a material without a preferred direction. This is an
  assumption about particular materials: it holds for water and glass, not for wood or crystals.

The body force `b` is an input, given per mass; for gravity it is the acceleration of free fall.

For matter made of finitely many particles that obey Newton's laws, the three balance laws are
theorems about averaged fields: see `ContinuumMechanics/FromParticles/`. They remain postulates here
because this theory does not refer to particles.

## Not covered
- The balance of energy and the second law: see `ContinuumMechanics/Thermodynamics/`.
- Shock waves and other discontinuities: the differential equations are derived for smooth fields.

## References
- L. D. Landau, E. M. Lifshitz, *Fluid Mechanics*, §1, §2, §7, §15
- M. E. Gurtin, *An Introduction to Continuum Mechanics*, Ch. V
-/

@[expose] public section

open scoped Matrix

namespace PhysicsMath.ContinuumMechanics

/-- **Conservation of mass**: the mass in every box changes only by the flow `ρ v` of matter through
its surface. -/
def IsMassConserved (ρ : ScalarField) (v : VectorField) : Prop :=
  IsBalanced ρ (fun x j => ρ x * v x j) 0

/-- **Balance of momentum**: the momentum `ρ v_i` in every box changes by the flow `ρ v_i v_j` of
matter, by the stress `σ_ij` on the surface and by the body force `ρ b_i`. -/
def IsMomentumBalanced (ρ : ScalarField) (v : VectorField) (σ : TensorField) (b : VectorField) :
    Prop :=
  ∀ i, IsBalanced (fun x => ρ x * v x i) (fun x j => ρ x * v x i * v x j - σ x i j)
    (fun x => ρ x * b x i)

/-- **Balance of angular momentum**: the moment of momentum `x_i ρ v_j - x_j ρ v_i` in every box
changes by the moments of the same flows and forces as the momentum. The position is
`x_i = x i.succ`, because `x 0` is the time. -/
def IsAngularMomentumBalanced (ρ : ScalarField) (v : VectorField) (σ : TensorField)
    (b : VectorField) : Prop :=
  ∀ i j : Fin 3, IsBalanced
    (fun x => x i.succ * (ρ x * v x j) - x j.succ * (ρ x * v x i))
    (fun x k => x i.succ * (ρ x * v x j * v x k - σ x j k)
      - x j.succ * (ρ x * v x i * v x k - σ x i k))
    (fun x => x i.succ * (ρ x * b x j) - x j.succ * (ρ x * b x i))

/-- **Isotropy** of a linear law `C` that gives the stress from the gradient of the displacement or
of the velocity: rotating the gradient rotates the stress in the same way. Only rotations are used,
not reflections. -/
def IsIsotropicResponse
    (C : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ R : Matrix (Fin 3) (Fin 3) ℝ, Rᵀ * R = 1 → R.det = 1 →
    ∀ G, C (R * G * Rᵀ) = R * C G * Rᵀ

end PhysicsMath.ContinuumMechanics
