module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PhysicsMath.CondensedMatter.Superconductivity.Basic

/-!
# Postulate: stationary free energy of a superconductor

The only physical postulate of this theory: a state `(ψ, A)` of a superconductor in equilibrium
makes the free energy `F = ∫ f d³x` of `freeEnergyDensity` stationary under all smooth variations
of the order parameter and of the vector potential with compact support.

The integral of `f` over all of space need not converge, so the principle is stated through the
change of the free energy, `∫ (f(ψ + ε η, A + ε a) - f(ψ, A)) d³x`, whose integrand vanishes
outside the supports of the variations.

## Inputs that are not derived
The form of the free energy density and its constants describe the material. It is an expansion in
powers of `ψ` and its derivatives, justified near the transition temperature; that expansion and
the existence of an order parameter are not derived here.

London's equations, the Meissner effect, flux quantization and the Josephson relations are not
assumed.

## Physical assumptions
- Stationarity of the Ginzburg–Landau free energy, stated as `IsStationary`.

## Main definitions
- `IsStationary M ψ A`: the state `(ψ, A)` makes the free energy of the material `M` stationary

## References
- M. Tinkham, *Introduction to Superconductivity*, ch. 4
- E. M. Lifshitz, L. P. Pitaevskii, *Statistical Physics*, Part 2, ch. V
-/

@[expose] public section

open MeasureTheory PhysicsMath.Electromagnetism.Electrostatics
open scoped ContDiff

namespace PhysicsMath.CondensedMatter.Superconductivity

/-- **Principle of stationary free energy**: the state `(ψ, A)` of a superconductor makes its free
energy stationary. That is, for all smooth compactly supported variations `η` of the order
parameter and `a` of the vector potential, the derivative of
`ε ↦ ∫ (f(ψ + ε η, A + ε a) - f(ψ, A)) d³x` at `ε = 0` is zero.

The regularity assumptions are that `ψ` and `A` are twice continuously differentiable. They also
make the integrals meaningful: the Lean integral of a non-integrable function is zero. -/
structure IsStationary (M : Material) (ψ : Space → ℂ) (A : Space → Space) : Prop where
  contDiff_order : ContDiff ℝ 2 ψ
  contDiff_potential : ContDiff ℝ 2 A
  stationary : ∀ (η : Space → ℂ) (a : Space → Space), ContDiff ℝ ∞ η → HasCompactSupport η →
    ContDiff ℝ ∞ a → HasCompactSupport a →
    HasDerivAt (fun ε : ℝ =>
      ∫ x, (freeEnergyDensity M (ψ + ε • η) (A + ε • a) x - freeEnergyDensity M ψ A x)) 0 0

end PhysicsMath.CondensedMatter.Superconductivity
