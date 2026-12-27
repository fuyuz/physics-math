module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Postulates: the symmetries of a free particle

A free particle is one that interacts with nothing. In an inertial frame, the physical assumption
is that nothing distinguishes one instant, place or direction from another, and that no inertial
frame is preferred. These are conditions on the Lagrangian `L(t, x, v)`, given here as a plain
function on a real inner product space `E`.

## Physical assumptions
- Homogeneity of time and space: `IsHomogeneous`.
- Isotropy of space: `IsIsotropic`.
- Galilean relativity: `IsGalileanInvariant`.

The three together are `IsFreeParticle`. No regularity of `L` is assumed.

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §3, §4
-/

@[expose] public section

open Function

namespace PhysicsMath.ClassicalMechanics.Galilean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Homogeneity of time and space**: no instant and no place is special, so the Lagrangian takes
the same value at any two times `s`, `t` and any two positions `x`, `y`. It can only depend on the
velocity. -/
def IsHomogeneous (L : ℝ → E → E → ℝ) : Prop :=
  ∀ s t x y v, L s x v = L t y v

/-- **Isotropy of space**: no direction is special, so turning the velocity by a linear isometry
`R` of `E` does not change the Lagrangian. Reflections are included. In one dimension they are the
only nontrivial isometries, so rotations alone would not restrict `L` there. -/
def IsIsotropic (L : ℝ → E → E → ℝ) : Prop :=
  ∀ (R : E ≃ₗᵢ[ℝ] E) t x v, L t x (R v) = L t x v

/-- **Galilean relativity**: the laws of motion are the same in a frame moving with any constant
velocity `u`. A boost adds `u` to the velocity, and two Lagrangians give the same equations of
motion when they differ by a total time derivative `dK/dt = ∂K/∂t + DK(x) v` of a function
`K(t, x)`, which may depend on `u`. The right-hand side is written as the derivative of `K` on
`ℝ × E` in the direction `(1, v)`.

Both sides are evaluated at the same `(t, x)`; the shift of the position by the boost is
irrelevant for a homogeneous Lagrangian. -/
def IsGalileanInvariant (L : ℝ → E → E → ℝ) : Prop :=
  ∀ u : E, ∃ K : ℝ → E → ℝ, Differentiable ℝ (uncurry K) ∧
    ∀ t x v, L t x (v + u) - L t x v = fderiv ℝ (uncurry K) (t, x) (1, v)

/-- The Lagrangian of a **free particle**: it has all the symmetries of empty space and of the
change between inertial frames. -/
structure IsFreeParticle (L : ℝ → E → E → ℝ) : Prop where
  /-- Homogeneity of time and space. -/
  homogeneous : IsHomogeneous L
  /-- Isotropy of space. -/
  isotropic : IsIsotropic L
  /-- Galilean relativity. -/
  galilean : IsGalileanInvariant L

end PhysicsMath.ClassicalMechanics.Galilean
