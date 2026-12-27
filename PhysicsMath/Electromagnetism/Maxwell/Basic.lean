module

public import PhysicsMath.Mathematics.PartialDeriv
public import PhysicsMath.SpaceTime.Minkowski.Basic

/-!
# The electromagnetic potential and field strength

Definitions only; nothing is assumed about nature here.

## Units and conventions
- Heaviside–Lorentz units with `c = 1`: there is no `4π` and no `ε₀` or `μ₀` in the field
  equations, and time and length have the same unit, so `x⁰ = t`.
- The signature is `(+, -, -, -)`, as in `SpaceTime/Minkowski/Basic.lean`.
- The potential is given by its covariant components `A_μ = (φ, -A)`, where `φ` is the scalar
  potential and `A` the vector potential.
- The current is given by its contravariant components `J^μ = (ρ, j)`, where `ρ` is the charge
  density and `j` the current density.
- The field strength is `F_μν = ∂_μ A_ν - ∂_ν A_μ`. The fields are `E^i = F_{0i}` and
  `(B¹, B², B³) = (F₃₂, F₁₃, F₂₁)`, which gives `E = -∇φ - ∂_t A` and `B = ∇ × A`
  (see `ThreeVector.lean`).

## Main definitions
- `Potential`, `Current`
- `fieldStrength`, `fieldStrengthUp`: `F_μν` and `F^μν`
- `lagrangianDensity`: `ℒ = -¼ F_μν F^μν - J^μ A_μ`
- `electricField`, `magneticField`

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §23, §28
- J. D. Jackson, *Classical Electrodynamics*, §11.9, §12.7
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open scoped ContDiff

namespace PhysicsMath.Electromagnetism.Maxwell

/-- The electromagnetic potential: covariant components `A_μ = (φ, -A)` at every event. -/
abbrev Potential := FourVector → (Fin 4 → ℝ)

/-- The four-current: contravariant components `J^μ = (ρ, j)` at every event. -/
abbrev Current := FourVector → (Fin 4 → ℝ)

/-- The field strength `F_μν = ∂_μ A_ν - ∂_ν A_μ`. -/
noncomputable def fieldStrength (A : Potential) (x : FourVector) (μ ν : Fin 4) : ℝ :=
  partialDeriv μ (fun y => A y ν) x - partialDeriv ν (fun y => A y μ) x

/-- The field strength with raised indices, `F^μν = η^μμ η^νν F_μν`. -/
noncomputable def fieldStrengthUp (A : Potential) (x : FourVector) (μ ν : Fin 4) : ℝ :=
  metricSign μ * metricSign ν * fieldStrength A x μ ν

/-- The Lagrangian density `ℒ = -¼ F_μν F^μν - J^μ A_μ` of the electromagnetic field coupled to
an external current. -/
noncomputable def lagrangianDensity (A : Potential) (J : Current) (x : FourVector) : ℝ :=
  -(1 / 4) * ∑ μ, ∑ ν, fieldStrength A x μ ν * fieldStrengthUp A x μ ν - ∑ μ, J x μ * A x μ

/-- The electric field `E^i = F_{0i}`. -/
noncomputable def electricField (A : Potential) (x : FourVector) : Fin 3 → ℝ :=
  fun i => fieldStrength A x 0 i.succ

/-- The magnetic field `(B¹, B², B³) = (F₃₂, F₁₃, F₂₁)`. -/
noncomputable def magneticField (A : Potential) (x : FourVector) : Fin 3 → ℝ :=
  ![fieldStrength A x 3 2, fieldStrength A x 1 3, fieldStrength A x 2 1]

variable {A : Potential} {n : ℕ∞ω}

/-- `F_μν = -F_νμ`. -/
theorem fieldStrength_antisymm (A : Potential) (x : FourVector) (μ ν : Fin 4) :
    fieldStrength A x μ ν = -fieldStrength A x ν μ := by
  simp only [fieldStrength, neg_sub]

/-- `F_μμ = 0`. -/
@[simp]
theorem fieldStrength_self (A : Potential) (x : FourVector) (μ : Fin 4) :
    fieldStrength A x μ μ = 0 :=
  sub_self _

/-- `F^μν = -F^νμ`. -/
theorem fieldStrengthUp_antisymm (A : Potential) (x : FourVector) (μ ν : Fin 4) :
    fieldStrengthUp A x μ ν = -fieldStrengthUp A x ν μ := by
  rw [fieldStrengthUp, fieldStrengthUp, fieldStrength_antisymm]
  ring

/-- The field strength of a `Cⁿ⁺¹` potential is `Cⁿ`. -/
theorem contDiff_fieldStrength (hA : ContDiff ℝ (n + 1) A) (μ ν : Fin 4) :
    ContDiff ℝ n fun x => fieldStrength A x μ ν :=
  (contDiff_partialDeriv (contDiff_pi.1 hA ν)).sub (contDiff_partialDeriv (contDiff_pi.1 hA μ))

theorem contDiff_fieldStrengthUp (hA : ContDiff ℝ (n + 1) A) (μ ν : Fin 4) :
    ContDiff ℝ n fun x => fieldStrengthUp A x μ ν :=
  contDiff_const.mul (contDiff_fieldStrength hA μ ν)

end PhysicsMath.Electromagnetism.Maxwell
