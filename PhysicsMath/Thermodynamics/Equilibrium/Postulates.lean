module

public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Postulates of equilibrium thermodynamics

The extensive quantities of a system, such as energy, volume and amount of matter, form a vector
`X` in a real normed space `E`. A substance is described by the set `D ⊆ E` of physically possible
values and by the entropy `S : E → ℝ`, which is used on `D` only. `D` and `S` are inputs, not
postulates. No assumption is an `axiom`; each theorem lists the ones it uses.

## Physical assumptions
- **The possible values form an open convex cone** (`IsStateCone`): systems can be joined and
  scaled, and every possible value can be changed a little in every direction.
- **Extensivity** (`IsExtensive`): scaling a system scales its entropy.
- **Second law for equilibrium states** (`IsSuperadditive`): when two systems of the same substance
  are joined and the wall between them is removed, entropy does not decrease.
- **Equilibrium** (`IsExchangeEquilibrium`): two systems that can exchange some of the quantities
  are in equilibrium if no allowed exchange raises the total entropy.
- **Positive temperature** (`HasPositiveTemperature`), for the variables `U`, `V`, `N` only:
  `∂S/∂U > 0`.

## Not covered
- Phase transitions, at which the entropy need not be differentiable or strictly concave: the
  results that use derivatives assume differentiability.
- Surfaces and long-range forces, such as gravity, for which extensivity fails.
- How equilibrium is reached, and states out of equilibrium.

## Main definitions
- `IsStateCone D`, `IsExtensive D S`, `IsSuperadditive D S`,
  `IsExchangeEquilibrium D₁ D₂ S₁ S₂ L X Y`, `HasPositiveTemperature D S`

## References
- H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2nd ed., Ch. 1–3, 8
-/

@[expose] public section

namespace PhysicsMath.Thermodynamics.Equilibrium

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The physically possible values of the extensive quantities form an open set that is closed
under addition and under multiplication by positive numbers. -/
structure IsStateCone (D : Set E) : Prop where
  isOpen : IsOpen D
  add_mem : ∀ X ∈ D, ∀ Y ∈ D, X + Y ∈ D
  smul_mem : ∀ t : ℝ, 0 < t → ∀ X ∈ D, t • X ∈ D

/-- **Extensivity**: the entropy of a system scaled by `t > 0` is `t` times its entropy. -/
def IsExtensive (D : Set E) (S : E → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ X ∈ D, S (t • X) = t * S X

/-- **Second law for equilibrium states**: joining two systems of the same substance and removing
the wall between them does not decrease the entropy. -/
def IsSuperadditive (D : Set E) (S : E → ℝ) : Prop :=
  ∀ X ∈ D, ∀ Y ∈ D, S X + S Y ≤ S (X + Y)

/-- **Equilibrium**: two systems, with entropies `S₁` and `S₂`, that can exchange the quantities in
the subspace `L`, are in equilibrium at `(X, Y)` if no allowed exchange raises the total entropy.
The first system then has `X + d` and the second `Y - d`, with `d ∈ L`. -/
structure IsExchangeEquilibrium (D₁ D₂ : Set E) (S₁ S₂ : E → ℝ) (L : Submodule ℝ E) (X Y : E) :
    Prop where
  mem_left : X ∈ D₁
  mem_right : Y ∈ D₂
  entropy_le : ∀ d ∈ L, X + d ∈ D₁ → Y - d ∈ D₂ → S₁ (X + d) + S₂ (Y - d) ≤ S₁ X + S₂ Y

/-- **Positive temperature**, for the variables `X 0 = U`, `X 1 = V`, `X 2 = N`: the entropy
increases with the energy, `∂S/∂U > 0`. Since the Lean derivative of a function that is not
differentiable is zero, this includes that `S` is differentiable on `D`. -/
def HasPositiveTemperature (D : Set (Fin 3 → ℝ)) (S : (Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ X ∈ D, 0 < fderiv ℝ S X (Pi.single 0 1)

end PhysicsMath.Thermodynamics.Equilibrium
