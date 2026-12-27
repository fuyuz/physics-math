module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.Electromagnetism.Maxwell.StationaryAction
public import PhysicsMath.Electromagnetism.Maxwell.ThreeVector

/-!
# Example: a plane wave in vacuum

The wave `A_y = sin (x - t)` of the vector potential, that is `A_2 = -sin (x¹ - x⁰)`, makes the
action with `J = 0` stationary. Its fields are `E = (0, cos (x - t), 0)` and
`B = (0, 0, cos (x - t))`: a linearly polarized wave moving in the `x` direction. This shows that
the postulate can be satisfied with a nonzero field.

## Main results
- `isStationary_planeWave`: the plane wave satisfies `IsStationary 0`
- `electricField_planeWave`, `magneticField_planeWave`: its fields

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §47
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open scoped ContDiff

namespace PhysicsMath.Electromagnetism.Maxwell

/-- The plane wave potential `A_μ = (0, 0, -sin (x¹ - x⁰), 0)`. -/
noncomputable def planeWave : Potential :=
  fun x => Pi.single 2 (-Real.sin (x 1 - x 0))

/-- The wave covector `k_μ = (-1, 1, 0, 0)` of the plane wave. -/
def planeWaveVector : Fin 4 → ℝ := ![-1, 1, 0, 0]

theorem contDiff_planeWave : ContDiff ℝ 2 planeWave := by
  refine contDiff_pi.2 fun ν => ?_
  rcases eq_or_ne ν 2 with rfl | hν
  · simp only [planeWave, Pi.single_eq_same]
    fun_prop
  · simpa [planeWave, hν] using contDiff_const

/-- The derivative of a function of the phase `x¹ - x⁰`. -/
theorem partialDeriv_comp_phase {f : ℝ → ℝ} {f' : ℝ} {x : FourVector}
    (hf : HasDerivAt f f' (x 1 - x 0)) (μ : Fin 4) :
    partialDeriv μ (fun y => f (y 1 - y 0)) x = f' * planeWaveVector μ := by
  have hphase := (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 4) x).fun_sub
    (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) x)
  have h := hf.comp_hasFDerivAt x hphase
  rw [partialDeriv, show (fun y : FourVector => f (y 1 - y 0)) = f ∘ fun y => y 1 - y 0 from rfl,
    h.fderiv]
  fin_cases μ <;> simp [planeWaveVector]

/-- `F_μν = -cos (x¹ - x⁰) (k_μ e_ν - k_ν e_μ)` with the polarization `e = (0, 0, 1, 0)`. -/
theorem fieldStrength_planeWave (x : FourVector) (μ ν : Fin 4) :
    fieldStrength planeWave x μ ν
      = -Real.cos (x 1 - x 0) * (planeWaveVector μ * (Pi.single 2 1 : Fin 4 → ℝ) ν
        - planeWaveVector ν * (Pi.single 2 1 : Fin 4 → ℝ) μ) := by
  have h : ∀ α β : Fin 4, partialDeriv α (fun y => planeWave y β) x
      = -Real.cos (x 1 - x 0) * planeWaveVector α * (Pi.single 2 1 : Fin 4 → ℝ) β := by
    intro α β
    rcases eq_or_ne β 2 with rfl | hβ
    · simp only [planeWave, Pi.single_eq_same, mul_one]
      exact partialDeriv_comp_phase (Real.hasDerivAt_sin _).fun_neg α
    · simp [planeWave, hβ]
  simp only [fieldStrength, h]
  ring

/-- The plane wave solves the vacuum field equations. -/
theorem solvesMaxwell_planeWave : SolvesMaxwell 0 planeWave := by
  refine ⟨contDiff_planeWave, fun x ν => ?_⟩
  have h : ∀ μ, partialDeriv μ (fun y => fieldStrengthUp planeWave y μ ν) x
      = metricSign μ * metricSign ν * (planeWaveVector μ * (Pi.single 2 1 : Fin 4 → ℝ) ν
        - planeWaveVector ν * (Pi.single 2 1 : Fin 4 → ℝ) μ)
        * (Real.sin (x 1 - x 0) * planeWaveVector μ) := by
    intro μ
    have hfun : (fun y => fieldStrengthUp planeWave y μ ν)
        = fun y => (fun s => metricSign μ * metricSign ν
          * (-Real.cos s * (planeWaveVector μ * (Pi.single 2 1 : Fin 4 → ℝ) ν
            - planeWaveVector ν * (Pi.single 2 1 : Fin 4 → ℝ) μ))) (y 1 - y 0) := by
      funext y
      rw [fieldStrengthUp, fieldStrength_planeWave]
    have hd := (((Real.hasDerivAt_cos (x 1 - x 0)).fun_neg.mul_const
      (planeWaveVector μ * (Pi.single 2 1 : Fin 4 → ℝ) ν
        - planeWaveVector ν * (Pi.single 2 1 : Fin 4 → ℝ) μ)).const_mul
      (metricSign μ * metricSign ν))
    rw [hfun, partialDeriv_comp_phase hd]
    ring
  simp only [h, Fin.sum_univ_four, Pi.zero_apply]
  simp [metricSign, planeWaveVector]

/-- **The postulate can be satisfied**: the plane wave makes the vacuum action stationary. -/
theorem isStationary_planeWave : IsStationary 0 planeWave :=
  solvesMaxwell_planeWave.isStationary

/-- `E = (0, cos (x - t), 0)`. -/
theorem electricField_planeWave (x : FourVector) :
    electricField planeWave x = ![0, Real.cos (x 1 - x 0), 0] := by
  funext i
  fin_cases i <;> simp [electricField, fieldStrength_planeWave, planeWaveVector]

/-- `B = (0, 0, cos (x - t))`. -/
theorem magneticField_planeWave (x : FourVector) :
    magneticField planeWave x = ![0, 0, Real.cos (x 1 - x 0)] := by
  funext i
  fin_cases i <;> simp [magneticField, fieldStrength_planeWave, planeWaveVector]

end PhysicsMath.Electromagnetism.Maxwell
