module

public import PhysicsMath.Electromagnetism.GuidedWaves.Rectangle
public import PhysicsMath.Mathematics.CosineCompleteness
public import PhysicsMath.Mathematics.RectangleEigenfunctions

/-!
# A rectangular waveguide has no other modes

A `C²` longitudinal component that solves `(Δ + γ²) u = 0` in the rectangle `[0, a] × [0, b]`
and satisfies the condition at the walls vanishes unless `γ²` is one of the values
`π²(m²/a² + n²/b²)`: with `m, n ≥ 1` for `E_z`, which vanishes on the walls, and with any
`m, n ≥ 0` for `B_z`, whose normal derivative vanishes.

## Physical assumptions
Those of `Tube.lean`: the functions are the longitudinal components of the fields in a tube with
perfectly conducting walls.

## Main results
- `eqOn_zero_of_helmholtz_dirichlet`: no other modes of `E_z` type
- `eqOn_zero_of_helmholtz_neumann`: no other modes of `B_z` type

## References
- J. D. Jackson, *Classical Electrodynamics*, §8.4
-/

@[expose] public section

open Complex Set PhysicsMath.Mathematics
open scoped Real

namespace PhysicsMath.Electromagnetism.GuidedWaves

variable {a b γ : ℝ} {u : Cross → ℂ}

/-- **No other modes of `E_z` type**: a solution of the Helmholtz equation that vanishes on the
walls is zero if `γ²` is none of the values `π²(m²/a² + n²/b²)`, `m, n ≥ 1`. -/
theorem eqOn_zero_of_helmholtz_dirichlet (ha : 0 < a) (hb : 0 < b) (hu : ContDiff ℝ 2 u)
    (heq : ∀ p ∈ Icc ![0, 0] ![a, b], crossLaplacian u p + (γ ^ 2 : ℝ) * u p = 0)
    (hx : ∀ y ∈ Icc 0 b, u ![0, y] = 0 ∧ u ![a, y] = 0)
    (hy : ∀ x ∈ Icc 0 a, u ![x, 0] = 0 ∧ u ![x, b] = 0)
    (hγ : ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → γ ^ 2 ≠ rectGammaSq a b m n) :
    EqOn u 0 (Icc ![0, 0] ![a, b]) :=
  eqOn_zero_of_dirichlet_eigen ha hb hu heq hx hy fun m n hm hn => hγ m n hm hn

/-- **No other modes of `B_z` type**: a solution of the Helmholtz equation whose normal derivative
vanishes on the walls is zero if `γ²` is none of the values `π²(m²/a² + n²/b²)`. -/
theorem eqOn_zero_of_helmholtz_neumann (ha : 0 < a) (hb : 0 < b) (hu : ContDiff ℝ 2 u)
    (heq : ∀ p ∈ Icc ![0, 0] ![a, b], crossLaplacian u p + (γ ^ 2 : ℝ) * u p = 0)
    (hx : ∀ y ∈ Icc 0 b, partialDeriv 0 u ![0, y] = 0 ∧ partialDeriv 0 u ![a, y] = 0)
    (hy : ∀ x ∈ Icc 0 a, partialDeriv 1 u ![x, 0] = 0 ∧ partialDeriv 1 u ![x, b] = 0)
    (hγ : ∀ m n : ℕ, γ ^ 2 ≠ rectGammaSq a b m n) :
    EqOn u 0 (Icc ![0, 0] ![a, b]) :=
  eqOn_zero_of_neumann_eigen ha hb hu heq hx hy hγ

end PhysicsMath.Electromagnetism.GuidedWaves
