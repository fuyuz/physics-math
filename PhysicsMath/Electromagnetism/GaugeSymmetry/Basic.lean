module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import PhysicsMath.SpaceTime.Minkowski.Basic

/-!
# Lagrangian densities of a vector potential at one spacetime point

Definitions only; nothing is assumed about nature. All quantities are evaluated at one spacetime
point, so they are finite-dimensional algebra.

## Conventions
- The signature is `(+, -, -, -)`, as in `PhysicsMath.SpaceTime.Minkowski`.
- `a μ = A_μ` are the covariant components of the potential, and `d μ ν = ∂_μ A_ν` its first
  derivatives.
- `F μ ν = F_μν = ∂_μ A_ν - ∂_ν A_μ`, so that `F 0 i = E_i` and `F i j = -ε_ijk B_k` (`c = 1`).

## Main definitions
- `LagrangianDensity`: a function of `A_μ` and `∂_μ A_ν` at one point
- `IsLorentz`, `IsRestrictedLorentz`, `parityMatrix`: Lorentz matrices
- `fieldStrength`: the field strength `F = d - dᵀ`
- `scalarInvariant`: `F_μν F^μν`
- `pseudoscalarInvariant`: `ε^μνρσ F_μν F_ρσ`

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §23, §25, §27
-/

@[expose] public section

open scoped Matrix

namespace PhysicsMath.Electromagnetism.GaugeSymmetry

open PhysicsMath.SpaceTime.Minkowski (metricSign)

/-- A Lagrangian density at one spacetime point, as a function of the potential `a μ = A_μ` and of
its first derivatives `d μ ν = ∂_μ A_ν` at that point. -/
abbrev LagrangianDensity := (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ → ℝ

/-- The Minkowski metric `η = diag(1, -1, -1, -1)` as a matrix. -/
def eta : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal metricSign

/-- A Lorentz matrix: `Λᵀ η Λ = η`. It preserves the Minkowski inner product. -/
def IsLorentz (Λ : Matrix (Fin 4) (Fin 4) ℝ) : Prop := Λᵀ * eta * Λ = eta

/-- A restricted (proper orthochronous) Lorentz matrix: one with `det Λ = 1` and `Λ⁰₀ > 0`. These
are the rotations, the boosts and their products. -/
structure IsRestrictedLorentz (Λ : Matrix (Fin 4) (Fin 4) ℝ) : Prop where
  isLorentz : IsLorentz Λ
  det_eq_one : Λ.det = 1
  time_pos : 0 < Λ 0 0

/-- Space inversion `(t, x, y, z) ↦ (t, -x, -y, -z)`. -/
def parityMatrix : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, -1, -1, -1]

/-- The field strength `F_μν = ∂_μ A_ν - ∂_ν A_μ` of the derivatives `d μ ν = ∂_μ A_ν`. -/
def fieldStrength (d : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ := d - dᵀ

/-- The scalar `F_μν F^μν = ∑ η_μμ η_νν (F_μν)²`, equal to `2 (|B|² - |E|²)`. -/
def scalarInvariant (F : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ μ, ∑ ν, metricSign μ * metricSign ν * F μ ν ^ 2

/-- The pseudoscalar `ε^μνρσ F_μν F_ρσ` with `ε^0123 = 1`. The Levi-Civita symbol vanishes unless
`(μ, ν, ρ, σ)` is a permutation of `(0, 1, 2, 3)`, and then it is the sign of that permutation, so
the sum runs over permutations. For antisymmetric `F` it equals `-8 E · B`. -/
def pseudoscalarInvariant (F : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ p : Equiv.Perm (Fin 4), ((Equiv.Perm.sign p : ℤ) : ℝ) * F (p 0) (p 1) * F (p 2) (p 3)

end PhysicsMath.Electromagnetism.GaugeSymmetry
