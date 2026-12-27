module

public import PhysicsMath.Electromagnetism.Maxwell.StationaryAction

/-!
# Gauge invariance

The field strength, the field equations and stationarity do not change under
`A_μ → A_μ + ∂_μ χ`.

## Physical assumptions
- `IsStationary.gauge` uses the principle of stationary action, `IsStationary`.

## Main results
- `fieldStrength_gauge`: `F_μν` is gauge invariant
- `SolvesMaxwell.gauge`, `IsStationary.gauge`: a gauge transform of a solution is a solution

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §18
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open scoped ContDiff

namespace PhysicsMath.Electromagnetism.Maxwell

variable {A : Potential} {J : Current} {χ : FourVector → ℝ} {n : ℕ∞ω}

/-- The four-gradient `∂_μ χ`, a potential that is pure gauge. -/
noncomputable def gradient (χ : FourVector → ℝ) : Potential :=
  fun x μ => partialDeriv μ χ x

theorem contDiff_gradient (hχ : ContDiff ℝ (n + 1) χ) : ContDiff ℝ n (gradient χ) :=
  contDiff_pi.2 fun _ => contDiff_partialDeriv hχ

/-- A pure gauge potential has no field. -/
theorem fieldStrength_gradient (hχ : ContDiff ℝ 2 χ) (x : FourVector) (μ ν : Fin 4) :
    fieldStrength (gradient χ) x μ ν = 0 :=
  sub_eq_zero.2 (partialDeriv_comm hχ μ ν x)

/-- **Gauge invariance** of the field strength: `F` does not change under
`A_μ → A_μ + ∂_μ χ`. -/
theorem fieldStrength_gauge (hA : Differentiable ℝ A) (hχ : ContDiff ℝ 2 χ) (x : FourVector)
    (μ ν : Fin 4) : fieldStrength (A + gradient χ) x μ ν = fieldStrength A x μ ν := by
  have hg : Differentiable ℝ (gradient χ) :=
    (contDiff_gradient (n := 1) hχ).differentiable one_ne_zero
  have h := fieldStrength_add_smul hA hg 1 x μ ν
  rwa [one_smul, one_mul, fieldStrength_gradient hχ, add_zero] at h

/-- A gauge transform of a solution of the field equations is a solution. The gauge function is
`C³` so that the new potential is again `C²`. -/
theorem SolvesMaxwell.gauge (h : SolvesMaxwell J A) (hχ : ContDiff ℝ 3 χ) :
    SolvesMaxwell J (A + gradient χ) := by
  refine ⟨h.contDiff.add (contDiff_gradient (n := 2) hχ), fun x ν => ?_⟩
  simp only [fieldStrengthUp, fieldStrength_gauge (h.contDiff.differentiable two_ne_zero)
    (hχ.of_le (by norm_num))]
  exact h.equation x ν

/-- Stationary action is gauge invariant. -/
theorem IsStationary.gauge (h : IsStationary J A) (hχ : ContDiff ℝ 3 χ) :
    IsStationary J (A + gradient χ) :=
  (h.solvesMaxwell.gauge hχ).isStationary

end PhysicsMath.Electromagnetism.Maxwell
