module

public import PhysicsMath.Electromagnetism.GaugeSymmetry.Basic
public import PhysicsMath.Electromagnetism.Maxwell.Basic

/-!
# A pointwise density along a potential field

Definitions only; nothing is assumed about nature. A `LagrangianDensity` is a function of `A_μ` and
`∂_μ A_ν` at one point. Here these values are taken from a potential field `A`.

## Main definitions
- `potentialDeriv A x`: the matrix of derivatives `∂_μ A_ν` at `x`
- `densityAlong ℒ A`: the function `x ↦ ℒ (A x) (∂_μ A_ν (x))`

## Main results
- `fieldStrength_potentialDeriv`: the pointwise field strength of `∂_μ A_ν (x)` is the field
  strength of the potential field at `x`

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §23, §27
-/

@[expose] public section

open PhysicsMath.SpaceTime.Minkowski

namespace PhysicsMath.Electromagnetism.GaugeSymmetry

open Maxwell (Potential)
open Mathematics (partialDeriv)

/-- The first derivatives `d μ ν = ∂_μ A_ν` of the potential field `A` at the event `x`. -/
noncomputable def potentialDeriv (A : Potential) (x : FourVector) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => partialDeriv μ (fun y => A y ν) x

/-- The density `ℒ` along the potential field `A`: `x ↦ ℒ (A x) (∂_μ A_ν (x))`. -/
noncomputable def densityAlong (ℒ : LagrangianDensity) (A : Potential) (x : FourVector) : ℝ :=
  ℒ (A x) (potentialDeriv A x)

/-- The two definitions of the field strength agree: `GaugeSymmetry.fieldStrength` of the
derivatives at `x` is `Maxwell.fieldStrength` of the field at `x`. -/
theorem fieldStrength_potentialDeriv (A : Potential) (x : FourVector) :
    fieldStrength (potentialDeriv A x) = Matrix.of (Maxwell.fieldStrength A x) :=
  rfl

end PhysicsMath.Electromagnetism.GaugeSymmetry
