module

public import PhysicsMath.ParticlePhysics.DiracEquation.Equation

/-!
# The Dirac Lagrangian density

`ℒ = Re [ψ̄ (i γ^μ D_μ - M) ψ]` with `ψ̄ = ψ† γ⁰`. A definition; nothing is assumed about nature
here.

## Conventions
As in `Equation.lean`. The real part is taken so that the action is real; `ψ̄ (i γ^μ D_μ - M) ψ`
differs from it by the imaginary number `(i/2) ∂_μ (ψ̄ γ^μ ψ)`, a total derivative.

## Main definitions
- `lagrangianDensity γ M q A ψ`

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §3.2
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DiracEquation

open Matrix Complex PhysicsMath.SpaceTime.Minkowski PhysicsMath.Electromagnetism.Maxwell

variable {m : Type*} [Fintype m]

/-- The Lagrangian density `Re [ψ† γ⁰ (i γ^μ D_μ - M) ψ]` of a spinor field of mass `M` and
charge `q` in the external potential `A`. -/
noncomputable def lagrangianDensity (γ : Fin 4 → Matrix m m ℂ) (M q : ℝ) (A : Potential)
    (ψ : SpinorField m) (x : FourVector) : ℝ :=
  (star (ψ x) ⬝ᵥ (γ 0 *ᵥ diracResidual γ M q A ψ x)).re

end PhysicsMath.ParticlePhysics.DiracEquation
