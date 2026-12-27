module

public import Mathlib.Topology.Instances.NNReal.Lemmas
public import PhysicsMath.Thermodynamics.AdiabaticAccessibility.Basic

/-!
# Postulates of adiabatic accessibility

The only primitive notion is a relation `R X Y` between compound states, written `X ≺ Y` by Lieb and
Yngvason: the state `Y` can be reached from `X` by a process whose only effect on the surroundings is
that a weight has been raised or lowered. No temperature, heat or work is assumed. No assumption is
an `axiom`; each theorem lists the ones it uses.

## Physical assumptions
- **Conservation of matter** (`IsConserving`): an adiabatic process does not change the amount of
  any kind of matter.
- **Transitivity** (A2, `IsTransitive`): adiabatic processes can be performed one after the other.
- **Consistency** (A3, `IsConsistent`): adiabatic processes on two systems can be performed side by
  side.
- **Scaling** (A4, `IsScalable`): what is possible does not depend on the size of the system.
- **Stability** (A6, `IsStable`): a process that is possible with the help of an arbitrarily small
  amount of further matter is possible without it.
- **Comparison** (`HasComparison`): of two compound states with the same amounts of every kind, at
  least one is accessible from the other.
- **Convex combination** (A7, `AllowsMixing`): only used for concavity of the entropy.

Splitting and recombining parts in the same state (A5) is built into the type of compound states,
see `Basic.lean`. Reflexivity (A1) follows from comparison (`HasComparison.refl`) and is not assumed.
`Examples/Independence.lean` shows that none of the first six follows from the others.

## Not covered
- The comparison property is assumed here. Lieb and Yngvason derive it from properties of simple
  systems, thermal contact and the zeroth law (§3–5).
- Temperature.
- Mixing of different kinds and chemical reactions, which change the amounts of the kinds (§6).

## Main definitions
- `IsAdiabatic kind R`, `HasComparison kind R`, `AllowsMixing R`

## References
- E. H. Lieb, J. Yngvason, *The physics and mathematics of the second law of thermodynamics*,
  Phys. Rep. 310 (1999) 1, §2
-/

@[expose] public section

open Filter
open scoped NNReal Topology

namespace PhysicsMath.Thermodynamics.AdiabaticAccessibility

variable {Γ ι : Type*}

/-- **Conservation of matter**: accessible states contain the same amount of every kind. -/
def IsConserving (kind : Γ → ι) (R : (Γ →₀ ℝ≥0) → (Γ →₀ ℝ≥0) → Prop) : Prop :=
  ∀ X Y, R X Y → amounts kind X = amounts kind Y

/-- **Transitivity** (A2): two adiabatic processes performed in succession are adiabatic. -/
def IsTransitive (R : (Γ →₀ ℝ≥0) → (Γ →₀ ℝ≥0) → Prop) : Prop :=
  ∀ X Y Z, R X Y → R Y Z → R X Z

/-- **Consistency** (A3): processes on two systems can be performed side by side. -/
def IsConsistent (R : (Γ →₀ ℝ≥0) → (Γ →₀ ℝ≥0) → Prop) : Prop :=
  ∀ X X' Y Y', R X X' → R Y Y' → R (X + Y) (X' + Y')

/-- **Scaling** (A4): a process remains possible if all amounts are multiplied by `t > 0`. -/
def IsScalable (R : (Γ →₀ ℝ≥0) → (Γ →₀ ℝ≥0) → Prop) : Prop :=
  ∀ X Y, ∀ t : ℝ≥0, 0 < t → R X Y → R (t • X) (t • Y)

/-- **Stability** (A6): if `Y` together with a small amount `ε • Z₁` is accessible from `X` together
with `ε • Z₀`, for a sequence of `ε > 0` tending to zero, then `Y` is accessible from `X`. -/
def IsStable (R : (Γ →₀ ℝ≥0) → (Γ →₀ ℝ≥0) → Prop) : Prop :=
  ∀ X Y Z₀ Z₁, ∀ ε : ℕ → ℝ≥0, (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
    (∀ n, R (X + ε n • Z₀) (Y + ε n • Z₁)) → R X Y

/-- The assumptions on adiabatic accessibility, apart from comparison. -/
structure IsAdiabatic (kind : Γ → ι) (R : (Γ →₀ ℝ≥0) → (Γ →₀ ℝ≥0) → Prop) : Prop where
  /-- Conservation of matter. -/
  conserving : IsConserving kind R
  /-- Transitivity (A2). -/
  transitive : IsTransitive R
  /-- Consistency (A3). -/
  consistent : IsConsistent R
  /-- Scaling (A4). -/
  scalable : IsScalable R
  /-- Stability (A6). -/
  stable : IsStable R

/-- **Comparison**: two compound states with the same amounts of every kind are comparable. -/
def HasComparison (kind : Γ → ι) (R : (Γ →₀ ℝ≥0) → (Γ →₀ ℝ≥0) → Prop) : Prop :=
  ∀ X Y, amounts kind X = amounts kind Y → R X Y ∨ R Y X

/-- **Convex combination** (A7), for one kind of matter whose states are points of a set `K` in a
real vector space of extensive quantities per unit, such as energy and volume. The parts `a` in the
state `x` and `b = 1 - a` in the state `y` can be united adiabatically into one unit whose
quantities are the average `a x + b y`. -/
def AllowsMixing {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Set E}
    (R : (K →₀ ℝ≥0) → (K →₀ ℝ≥0) → Prop) : Prop :=
  ∀ x y z : K, ∀ a b : ℝ≥0, a + b = 1 → (z : E) = (a : ℝ) • (x : E) + (b : ℝ) • (y : E) →
    R (Finsupp.single x a + Finsupp.single y b) (Finsupp.single z 1)

end PhysicsMath.Thermodynamics.AdiabaticAccessibility
