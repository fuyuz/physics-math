module

public import PhysicsMath.Mathematics.PartialDeriv
public import PhysicsMath.SpaceTime.Minkowski.Basic

/-!
# Postulate: Maxwell's equations in two linear media with a plane interface

Two homogeneous, isotropic, transparent media fill the half-spaces `z < 0` and `z > 0`. The only
physical postulate of this theory is `SolvesInterface`: Maxwell's equations without free charges
and currents in each medium, and continuity of the tangential components of `E` and `H` at the
plane `z = 0`.

The conditions at the plane are not independent of the equations: `Weak.lean` derives them from
Maxwell's equations in the sense of distributions on all of spacetime.

## Physical input
The **linear response of the medium**: the material is described by two constants `ε, μ > 0` with
`D = εE` and `B = μH`. This is a property of the material that the vacuum theory
`Electromagnetism/Maxwell/` does not provide.
Also assumed are the macroscopic Maxwell equations `∇·D = 0`, `∇×H = ∂_t D`, `∇·B = 0`,
`∇×E = -∂_t B` (derived for the averaged charges of molecules in `Electromagnetism/Matter/`) and
the absence of surface charges and currents. For `ε = μ = 1` the equations are the vacuum equations
(`Vacuum.lean`).

The continuity of the **normal** components of `D` and `B` is *not* assumed: it follows from the
equations and the tangential conditions up to fields that are constant in time
(`Normal.lean`), and hence holds for waves of nonzero frequency. A static field that satisfies
`SolvesInterface` may carry a surface charge (`exists_solvesInterface_not_weak`).

Not covered: dispersion, absorption, anisotropic media, nonlinear response, radiation by sources.

## Coordinates and units
Events are `x = (t, x, y, z)` as in `SpaceTime/Minkowski/`, with `c = 1` and Heaviside–Lorentz
units. The components `0, 1, 2` of a field are its `x, y, z` components; the interface is
`x 3 = 0`. Field values lie in a real normed space `V`: `V = ℝ` for physical fields and `V = ℂ`
for the complex notation, whose real part is a physical field (`Normal.lean`).

## Main definitions
- `Medium`: the constants `ε, μ > 0`
- `MaxwellAt`: the macroscopic Maxwell equations in a medium at an event
- `SolvesInterface`: the postulate

## References
- J. D. Jackson, *Classical Electrodynamics*, §I.5, §7.3
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open scoped ContDiff

namespace PhysicsMath.Optics.Interfaces

/-- A homogeneous, isotropic, transparent medium: `D = εE` and `B = μH` with constant positive
permittivity `ε` and permeability `μ`. -/
structure Medium where
  /-- The permittivity `ε`. -/
  ε : ℝ
  /-- The permeability `μ`. -/
  μ : ℝ
  ε_pos : 0 < ε
  μ_pos : 0 < μ

/-- A spatial vector field on spacetime, such as `E` or `B`. -/
abbrev VectorField (V : Type*) := FourVector → Fin 3 → V

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The divergence `∇ · F`. -/
noncomputable def divergence (F : VectorField V) (x : FourVector) : V :=
  ∑ i : Fin 3, partialDeriv i.succ (fun y => F y i) x

/-- The curl `∇ × F`. -/
noncomputable def curl (F : VectorField V) (x : FourVector) : Fin 3 → V :=
  ![partialDeriv 2 (fun y => F y 2) x - partialDeriv 3 (fun y => F y 1) x,
    partialDeriv 3 (fun y => F y 0) x - partialDeriv 1 (fun y => F y 2) x,
    partialDeriv 1 (fun y => F y 1) x - partialDeriv 2 (fun y => F y 0) x]

/-- Maxwell's equations without free charges and currents in the medium `M`, with `D = εE` and
`H = B/μ`, at the event `x`. -/
structure MaxwellAt (M : Medium) (E B : VectorField V) (x : FourVector) : Prop where
  /-- Gauss's law `∇ · D = 0`. -/
  gauss : M.ε • divergence E x = 0
  /-- Ampère–Maxwell law `∇ × H = ∂_t D`. -/
  ampere : ∀ i, M.μ⁻¹ • curl B x i = M.ε • partialDeriv 0 (fun y => E y i) x
  /-- No magnetic charges, `∇ · B = 0`. -/
  gauss_magnetism : divergence B x = 0
  /-- Faraday's law `∇ × E = -∂_t B`. -/
  faraday : ∀ i, curl E x i = -partialDeriv 0 (fun y => B y i) x

/-- **Postulate**: the fields `E₁, B₁` in the medium `M₁` (the half-space `z ≤ 0`) and `E₂, B₂` in
the medium `M₂` (the half-space `z ≥ 0`) are continuously differentiable, satisfy Maxwell's
equations in their half-space, and the tangential components of `E` and `H = B/μ` are continuous
at the interface `z = 0` at all times. -/
structure SolvesInterface (M₁ M₂ : Medium) (E₁ B₁ E₂ B₂ : VectorField V) : Prop where
  contDiff_E₁ : ContDiff ℝ 1 E₁
  contDiff_B₁ : ContDiff ℝ 1 B₁
  contDiff_E₂ : ContDiff ℝ 1 E₂
  contDiff_B₂ : ContDiff ℝ 1 B₂
  maxwell₁ : ∀ x : FourVector, x 3 ≤ 0 → MaxwellAt M₁ E₁ B₁ x
  maxwell₂ : ∀ x : FourVector, 0 ≤ x 3 → MaxwellAt M₂ E₂ B₂ x
  /-- `E_x` and `E_y` are continuous at the interface. -/
  tangential_E : ∀ x : FourVector, x 3 = 0 → E₁ x 0 = E₂ x 0 ∧ E₁ x 1 = E₂ x 1
  /-- `H_x` and `H_y` are continuous at the interface. -/
  tangential_H : ∀ x : FourVector, x 3 = 0 →
    M₁.μ⁻¹ • B₁ x 0 = M₂.μ⁻¹ • B₂ x 0 ∧ M₁.μ⁻¹ • B₁ x 1 = M₂.μ⁻¹ • B₂ x 1

end PhysicsMath.Optics.Interfaces
