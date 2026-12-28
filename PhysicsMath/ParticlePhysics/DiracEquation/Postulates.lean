module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import PhysicsMath.ParticlePhysics.DiracEquation.Lagrangian

/-!
# Postulate: stationary action for the spinor field

The only physical postulate of this theory: the field realized in nature makes the action
`S[ψ] = ∫ ℒ d⁴x` stationary under variations of compact support. It is the principle of
stationary action of the other field theories, applied to the Dirac Lagrangian density. As the
integral of `ℒ` over all of spacetime need not converge, the principle is stated through the change
of the action.

## Inputs that are not derived
The Lagrangian density `lagrangianDensity` describes the system; this theory takes it as an input,
together with the gamma matrices, the mass, the charge and the external potential `A`. The
potential is not affected by the particle here. The field `ψ` is a classical field with commuting
values; its quantization, and with it the exclusion principle, is not described.

## Physical assumptions
- The principle of stationary action for `lagrangianDensity`, stated as `IsStationary`.

## Main definitions
- `IsStationary γ M q A ψ`

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §3.2
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DiracEquation

open MeasureTheory PhysicsMath.SpaceTime.Minkowski PhysicsMath.Electromagnetism.Maxwell
open scoped ContDiff

variable {m : Type*} [Fintype m]

/-- **Principle of stationary action**: for every smooth compactly supported variation `η`, the
derivative of `ε ↦ ∫ (ℒ(ψ + ε η) - ℒ(ψ)) d⁴x` at `ε = 0` is zero.

The regularity assumptions are that `ψ` is continuously differentiable and `A` is continuous. They
also make the integrals meaningful: the Lean integral of a non-integrable function is zero. -/
structure IsStationary (γ : Fin 4 → Matrix m m ℂ) (M q : ℝ) (A : Potential)
    (ψ : SpinorField m) : Prop where
  contDiff : ContDiff ℝ 1 ψ
  continuous_potential : Continuous A
  stationary : ∀ η : SpinorField m, ContDiff ℝ ∞ η → HasCompactSupport η →
    HasDerivAt (fun ε : ℝ => ∫ x, (lagrangianDensity γ M q A (ψ + ε • η) x
      - lagrangianDensity γ M q A ψ x)) 0 0

end PhysicsMath.ParticlePhysics.DiracEquation
