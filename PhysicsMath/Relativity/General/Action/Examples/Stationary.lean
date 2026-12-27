module

public import PhysicsMath.Relativity.General.Action.StationaryAction
public import PhysicsMath.Relativity.General.Examples.DeSitter
public import PhysicsMath.Relativity.General.Examples.Minkowski

/-!
# Metrics that are, and are not, stationary

The principle of stationary action is satisfiable: Minkowski spacetime is stationary for `Λ = 0` and
de Sitter spacetime for `Λ = 3 H²`, both without matter. It is not satisfied by every metric:
for `H ≠ 0` de Sitter spacetime is not stationary for `Λ = 0`.

A matter action with a nonzero stress-energy tensor is the one of a constant vacuum energy density
`ρ`, `S_m = -∫ ρ √|det g|`, whose stress-energy tensor is `ρ g_μν`. With it, de Sitter spacetime
is stationary for `Λ = 0` if `κ ρ = 3 H²`.

## Physical assumptions
- The principle of stationary action, `IsStationaryAction` (from `Action/Postulates.lean`).

## Main results
- `isStationaryAction_minkowskiMetric`
- `isStationaryAction_deSitterMetric_iff`, `not_isStationaryAction_deSitterMetric`
- `isStressEnergy_vacuumEnergy`, `isStationaryAction_deSitterMetric_vacuumEnergy`

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §95
-/

@[expose] public section

open scoped Matrix
open MeasureTheory PhysicsMath.Mathematics.PseudoRiemannian

namespace PhysicsMath.Relativity.General

variable {κ : ℝ}

/-- Minkowski spacetime makes the action without matter and with `Λ = 0` stationary. -/
theorem isStationaryAction_minkowskiMetric (hκ : κ ≠ 0) :
    IsStationaryAction minkowskiMetric 0 κ (fun _ _ => 0) :=
  (isStationaryAction_vacuum_iff hκ).2 (satisfiesEinsteinEquation_minkowskiMetric κ)

/-- De Sitter spacetime makes the action without matter stationary exactly when `Λ = 3 H²`. -/
theorem isStationaryAction_deSitterMetric_iff (H Λ : ℝ) (hκ : κ ≠ 0) :
    IsStationaryAction (deSitterMetric H) Λ κ (fun _ _ => 0) ↔ Λ = 3 * H ^ 2 := by
  rw [isStationaryAction_vacuum_iff hκ, satisfiesEinsteinEquation_deSitterMetric_iff]

/-- For `H ≠ 0` de Sitter spacetime does not make the action with `Λ = 0` and without matter
stationary. -/
theorem not_isStationaryAction_deSitterMetric {H : ℝ} (hH : H ≠ 0) (hκ : κ ≠ 0) :
    ¬IsStationaryAction (deSitterMetric H) 0 κ (fun _ _ => 0) := by
  rw [isStationaryAction_vacuum_iff hκ]
  exact not_satisfiesEinsteinEquation_deSitterMetric hH κ

/-- The matter action `-∫ ρ √|det g|` of a constant vacuum energy density `ρ`. -/
noncomputable def vacuumEnergyAction {n : ℕ} (g : ChartMetric n) (ρ : ℝ) :
    MatterActionChange g :=
  fun h ε => -ρ * ∫ x, ((g.perturb h ε).volumeDensity x - g.volumeDensity x)

/-- The stress-energy tensor of a vacuum energy is `T_μν = ρ g_μν`. -/
theorem isStressEnergy_vacuumEnergy {n : ℕ} (g : ChartMetric n) (ρ : ℝ) :
    IsStressEnergy g (vacuumEnergyAction g ρ) (fun x => ρ • g.toFun x) where
  isSymm x hx := (g.isSymm x hx).smul ρ
  continuousOn a b x hx :=
    (continuousAt_const.mul (g.smooth x hx a b).continuousAt).continuousWithinAt
  variation h := by
    refine ((g.hasDerivAt_volume h).2.const_mul (-ρ)).congr_deriv ?_
    have heq : (fun x => g.volumeDensity x
          * (g.inverse x * (ρ • g.toFun x) * g.inverse x * h.toFun x).trace)
        = fun x => (2 * ρ) * (g.volumeDensity x / 2 * (g.inverse x * h.toFun x).trace) := by
      funext x
      by_cases hx : x ∈ g.domain
      · rw [Matrix.mul_smul, g.inverse_mul hx, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
          Matrix.trace_smul, smul_eq_mul]
        ring
      · rw [image_eq_zero_of_notMem_tsupport fun hh => hx (h.tsupport_subset hh)]
        simp
    rw [heq, integral_const_mul]
    ring

/-- With a vacuum energy `ρ = 3 H² / κ` and `Λ = 0`, de Sitter spacetime is stationary: a vacuum
energy acts like a cosmological constant `κ ρ`. -/
theorem isStationaryAction_deSitterMetric_vacuumEnergy (H : ℝ) (hκ : κ ≠ 0) :
    IsStationaryAction (deSitterMetric H) 0 κ
      (vacuumEnergyAction (deSitterMetric H) (3 * H ^ 2 / κ)) := by
  refine (isStationaryAction_iff_satisfiesEinsteinEquation
    (isStressEnergy_vacuumEnergy (deSitterMetric H) _) hκ).2 fun x _ => ?_
  rw [einstein_deSitterMetric, zero_smul, sub_zero, smul_smul, mul_div_cancel₀ _ hκ]

end PhysicsMath.Relativity.General
