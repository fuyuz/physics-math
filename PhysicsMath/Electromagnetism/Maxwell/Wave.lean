module

public import PhysicsMath.Electromagnetism.Maxwell.Bianchi
public import PhysicsMath.Electromagnetism.Maxwell.FieldEquations
public import PhysicsMath.Electromagnetism.Maxwell.ThreeVector

/-!
# The wave equation for the field strength

The field equations and the Bianchi identity give `□ F_μν = ∂_μ J_ν - ∂_ν J_μ`, where
`□ = ∂_t² - ∇²` and `J_ν = η_νν J^ν`. In vacuum every component of the field is a wave with
speed `1`, the speed of light in these units.

## Physical assumptions
- The field equations `SolvesMaxwell`, which follow from stationary action
  (`StationaryAction.lean`). The potential is assumed `C³`.

## Main results
- `SolvesMaxwell.dalembertian_fieldStrength`: `□ F_μν = ∂_μ J_ν - ∂_ν J_μ`
- `SolvesMaxwell.dalembertian_fieldStrength_vacuum`: `□ F_μν = 0` if `J = 0`

## References
- J. D. Jackson, *Classical Electrodynamics*, §6.3, §12.11
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open scoped ContDiff

namespace PhysicsMath.Electromagnetism.Maxwell

/-- The d'Alembert operator `□ f = η^κκ ∂_κ ∂_κ f = ∂_t² f - ∇² f`. -/
noncomputable def dalembertian (f : FourVector → ℝ) (x : FourVector) : ℝ :=
  ∑ κ, metricSign κ * partialDeriv κ (partialDeriv κ f) x

variable {A : Potential} {J : Current}

/-- The field equations with the derivative index summed against the metric:
`∑_κ η_κκ ∂_κ F_κν = η_νν J^ν`. -/
theorem SolvesMaxwell.sum_metricSign_partialDeriv (h : SolvesMaxwell J A) (ν : Fin 4)
    (x : FourVector) :
    ∑ κ, metricSign κ * partialDeriv κ (fun y => fieldStrength A y κ ν) x
      = metricSign ν * J x ν := by
  have hsq : metricSign ν * metricSign ν = 1 := by fin_cases ν <;> simp [metricSign]
  rw [← h.equation x ν, Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [partialDeriv_fieldStrengthUp h.contDiff]
  linear_combination
    (-(metricSign κ * partialDeriv κ (fun y => fieldStrength A y κ ν) x)) * hsq

/-- **Wave equation** for the field with sources: `□ F_μν = ∂_μ J_ν - ∂_ν J_μ`. -/
theorem SolvesMaxwell.dalembertian_fieldStrength (h : SolvesMaxwell J A) (hA : ContDiff ℝ 3 A)
    (μ ν : Fin 4) (x : FourVector) :
    dalembertian (fun y => fieldStrength A y μ ν) x
      = partialDeriv μ (fun y => metricSign ν * J y ν) x
        - partialDeriv ν (fun y => metricSign μ * J y μ) x := by
  have hF : ∀ α β : Fin 4, ContDiff ℝ 2 fun y => fieldStrength A y α β :=
    contDiff_fieldStrength (n := 2) hA
  have hdF : ∀ γ α β : Fin 4,
      DifferentiableAt ℝ (partialDeriv γ fun y => fieldStrength A y α β) x := fun γ α β =>
    (contDiff_partialDeriv (n := 1) (hF α β)).differentiable one_ne_zero x
  -- `∂_α` of the field equations
  have hdiv : ∀ α β : Fin 4,
      ∑ κ, metricSign κ * partialDeriv κ (partialDeriv α fun y => fieldStrength A y κ β) x
        = partialDeriv α (fun y => metricSign β * J y β) x := by
    intro α β
    rw [← funext (h.sum_metricSign_partialDeriv β),
      partialDeriv_sum fun κ _ => (hdF κ κ β).const_mul _]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [partialDeriv_const_mul _ (hdF κ κ β), partialDeriv_comm (hF κ β)]
  -- `∂_κ` of the Bianchi identity
  have hbianchi : ∀ κ : Fin 4,
      partialDeriv κ (partialDeriv κ fun y => fieldStrength A y μ ν) x
        = partialDeriv κ (partialDeriv μ fun y => fieldStrength A y κ ν) x
          - partialDeriv κ (partialDeriv ν fun y => fieldStrength A y κ μ) x := by
    intro κ
    have hfun : (partialDeriv κ fun y => fieldStrength A y μ ν)
        = fun z => partialDeriv μ (fun y => fieldStrength A y κ ν) z
          - partialDeriv ν (fun y => fieldStrength A y κ μ) z := by
      funext z
      have hc := partialDeriv_fieldStrength_cyclic h.contDiff κ μ ν z
      rw [partialDeriv_fieldStrength_swap A μ ν κ] at hc
      linear_combination hc
    rw [hfun, partialDeriv_sub (hdF _ _ _) (hdF _ _ _)]
  simp only [dalembertian, hbianchi, mul_sub, Finset.sum_sub_distrib, hdiv]

/-- **Electromagnetic waves**: in vacuum every component of `F` satisfies the wave equation. -/
theorem SolvesMaxwell.dalembertian_fieldStrength_vacuum (h : SolvesMaxwell 0 A)
    (hA : ContDiff ℝ 3 A) (μ ν : Fin 4) (x : FourVector) :
    dalembertian (fun y => fieldStrength A y μ ν) x = 0 := by
  simp [h.dalembertian_fieldStrength hA]

end PhysicsMath.Electromagnetism.Maxwell
