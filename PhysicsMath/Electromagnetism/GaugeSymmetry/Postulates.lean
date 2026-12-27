module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PhysicsMath.Electromagnetism.GaugeSymmetry.PotentialField

/-!
# Postulates of the free electromagnetic field

The assumptions on the Lagrangian density `ℒ` of the free electromagnetic field, as separate
predicates. No assumption is an `axiom`; each theorem lists the ones it uses.

## Physical assumptions
- **Locality and homogeneity** are built into the type `LagrangianDensity`: the density at a point
  depends only on the potential `A_μ` and its first derivatives `∂_μ A_ν` at that point, and not
  explicitly on the point. So it involves no values at other points, no higher derivatives and no
  preferred place or time.
- **Gauge symmetry** (`GaugeInvariance`): `A_μ` and `A_μ + ∂_μ χ` describe the same physics.
- **Lorentz symmetry** (`RestrictedLorentzSymmetry`, `ParitySymmetry`, `LorentzSymmetry`): no
  inertial frame is preferred.
- **Superposition principle** (`Superposition`): the field equations are linear, so the density is
  a quadratic form in `(A_μ, ∂_μ A_ν)`.
- **Principle of stationary action** (`IsStationary`): the potential realized in nature makes the
  action `∫ ℒ d⁴x` stationary under variations of compact support. It is the principle of
  `Maxwell/Postulates.lean`, stated for any density `ℒ`; `StationaryAction.lean` shows that the two
  agree for `ℒ = -¼ F_μν F^μν`.

The free field means that there are no charges or currents.

## Main definitions
- `GaugeInvariance`, `RestrictedLorentzSymmetry`, `ParitySymmetry`, `LorentzSymmetry`,
  `Superposition`: the symmetries of a density
- `IsStationary ℒ A`: the potential `A` makes the action of `ℒ` stationary

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §27
-/

@[expose] public section

open MeasureTheory PhysicsMath.SpaceTime.Minkowski
open scoped Matrix ContDiff

namespace PhysicsMath.Electromagnetism.GaugeSymmetry

open Maxwell (Potential)

/-- **Gauge symmetry** at a point. A gauge transformation `A_μ → A_μ + ∂_μ χ` adds the gradient
`g μ = ∂_μ χ` to the potential and the Hessian `s μ ν = ∂_μ ∂_ν χ`, a symmetric matrix, to its
derivatives. Every such pair `(g, s)` occurs for some smooth `χ`
(`exists_contDiff_gradient_hessian`), so this is invariance under all of them. -/
def GaugeInvariance (ℒ : LagrangianDensity) : Prop :=
  ∀ (a g : Fin 4 → ℝ) (d s : Matrix (Fin 4) (Fin 4) ℝ), s.IsSymm →
    ℒ (a + g) (d + s) = ℒ a d

/-- Invariance of `ℒ` under one linear change of coordinates `Λ`, acting on the covariant
components `A_μ → Λ^α_μ A_α` and `∂_μ A_ν → Λ^α_μ Λ^β_ν ∂_α A_β`. -/
def InvariantUnder (ℒ : LagrangianDensity) (Λ : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ a d, ℒ (Λᵀ *ᵥ a) (Λᵀ * d * Λ) = ℒ a d

/-- **Restricted Lorentz symmetry**: invariance under rotations, boosts and their products. -/
def RestrictedLorentzSymmetry (ℒ : LagrangianDensity) : Prop :=
  ∀ Λ, IsRestrictedLorentz Λ → InvariantUnder ℒ Λ

/-- **Parity symmetry**: invariance under space inversion. This is an independent assumption, which
is not true of all of nature (the weak interaction violates it). -/
def ParitySymmetry (ℒ : LagrangianDensity) : Prop := InvariantUnder ℒ parityMatrix

/-- **Full Lorentz symmetry**: invariance under all Lorentz matrices, including space inversion and
time reversal. -/
def LorentzSymmetry (ℒ : LagrangianDensity) : Prop := ∀ Λ, IsLorentz Λ → InvariantUnder ℒ Λ

/-- **Superposition principle**: sums and multiples of solutions of the field equations are again
solutions. It is stated here as a condition on the density, namely that it is a quadratic form in
`(A_μ, ∂_μ A_ν)`, which makes the Euler–Lagrange equations linear and homogeneous. The converse
(linear field equations force a quadratic density up to total derivatives and constants) is not
proved here. -/
def Superposition (ℒ : LagrangianDensity) : Prop :=
  ∃ Q : QuadraticForm ℝ ((Fin 4 → ℝ) × Matrix (Fin 4) (Fin 4) ℝ), ∀ a d, ℒ a d = Q (a, d)

/-- **Principle of stationary action** for the density `ℒ`: the potential `A` is twice continuously
differentiable and, for every smooth compactly supported variation `a`, the derivative of
`ε ↦ ∫ (ℒ(A + ε a) - ℒ(A)) d⁴x` at `ε = 0` is zero.

The Lean integral of a non-integrable function is zero, so this says what it should only if the
integrand is integrable. That is the case for a continuous `ℒ`, such as `invariantDensity`; for an
arbitrary function `ℒ` it need not be. -/
structure IsStationary (ℒ : LagrangianDensity) (A : Potential) : Prop where
  contDiff : ContDiff ℝ 2 A
  stationary : ∀ a : Potential, ContDiff ℝ ∞ a → HasCompactSupport a →
    HasDerivAt (fun ε : ℝ => ∫ x, (densityAlong ℒ (A + ε • a) x - densityAlong ℒ A x)) 0 0

end PhysicsMath.Electromagnetism.GaugeSymmetry
