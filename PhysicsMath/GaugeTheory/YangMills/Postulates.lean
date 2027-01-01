module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PhysicsMath.GaugeTheory.YangMills.Lagrangian

/-!
# Postulate: stationary action for the gauge field

The only physical postulate of this theory: the `𝔤`-valued potential realized in nature makes the
action `S[A] = ∫ ℒ d⁴x` stationary under `𝔤`-valued variations of compact support.

The integral of `ℒ` over all of spacetime need not converge, so the principle is stated through the
change of the action, `∫ (ℒ(A + ε a) - ℒ(A)) d⁴x`, whose integrand vanishes outside the support
of the variation `a`. This is the principle of `Electromagnetism/Maxwell/Postulates.lean`, applied
to matrix-valued potentials.

## Inputs that are not derived
The space `𝔤` of values of the potential (and with it the gauge group), the constant `c` and the
Lagrangian density `ℒ = (c/2) Re tr (F_μν F^μν) + Re tr (J^μ A_μ)` describe the system. For
`su(2)`, `Classification.lean` shows that gauge symmetry, restricted Lorentz symmetry and a
quadratic dependence on `F` determine the free part up to two constants, and `ThetaTerm.lean` shows
that the second term does not contribute to the field equations. The current `J` is an external
source; the motion of the matter that carries it is not described.

## Physical assumptions
- The principle of stationary action for `lagrangianDensity`, stated as `IsStationary`.

## What is not covered
Principal bundles and topologically nontrivial fields, curved spacetime, spinor matter, and the
quantum theory.

## Main definitions
- `IsStationary 𝔤 c J A`: the potential `A` makes the action with source `J` stationary

## References
- C. N. Yang, R. L. Mills, *Conservation of isotopic spin and isotopic gauge invariance*, Phys. Rev.
  96 (1954) 191
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §15
-/

@[expose] public section

open MeasureTheory Matrix PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open scoped ContDiff Matrix.Norms.Operator

namespace PhysicsMath.GaugeTheory.YangMills

/-- **Principle of stationary action**: the `𝔤`-valued potential `A` makes the action with the
`𝔤`-valued external current `J` stationary. That is, for every smooth compactly supported
`𝔤`-valued variation `a`, the derivative of `ε ↦ ∫ (ℒ(A + ε a) - ℒ(A)) d⁴x` at `ε = 0` is zero.

The regularity assumptions are that `A` is twice continuously differentiable and `J` is
continuous. They also make the integrals meaningful. -/
structure IsStationary {n : ℕ} (𝔤 : GaugeAlgebra n) (c : ℝ) (J : Current n) (A : Potential n) :
    Prop where
  contDiff : ContDiff ℝ 2 A
  takesValues : TakesValues 𝔤 A
  continuous_current : Continuous J
  current_takesValues : TakesValues 𝔤 J
  stationary : ∀ a : Potential n, ContDiff ℝ ∞ a → HasCompactSupport a → TakesValues 𝔤 a →
    HasDerivAt (fun ε : ℝ => ∫ x, (lagrangianDensity c (A + ε • a) J x
      - lagrangianDensity c A J x)) 0 0

end PhysicsMath.GaugeTheory.YangMills
