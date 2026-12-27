module

public import PhysicsMath.Electromagnetism.Electrostatics.Static
public import PhysicsMath.Mathematics.NewtonPotential

/-!
# The solution of Poisson's equation

For a charge density `ρ` of class `C²` with compact support, the superposition of Coulomb
potentials `φ(x) = ∫ ρ(y)/(4π|x - y|) dy` is `C²` and satisfies `-Δφ = ρ`. Hence it is a solution
of Maxwell's equations with the charge density `ρ` at rest.

## Physical assumptions
- The static field equations, `Electrostatics/Static.lean`.
- The charges are distributed with a `C²` density of compact support.

## Main results
- `contDiff_coulombSolution`, `neg_laplacian_coulombSolution`: `φ` is `C²` and `-Δφ = ρ`
- `solvesMaxwell_coulombSolution`: the static potential `φ` solves Maxwell's equations
- `tendsto_coulombSolution`: `φ → 0` at infinity

## References
- J. D. Jackson, *Classical Electrodynamics*, §1.7
- L. C. Evans, *Partial Differential Equations*, §2.2.1
-/

@[expose] public section

open MeasureTheory Filter PhysicsMath.Mathematics PhysicsMath.Electromagnetism.Maxwell
open scoped Topology ContDiff Real

namespace PhysicsMath.Electromagnetism.Electrostatics

variable {ρ : Space → ℝ}

/-- The potential `∫ ρ(y)/(4π|x - y|) dy` of the charge density `ρ`. -/
theorem newtonPotential_eq_coulomb (ρ : Space → ℝ) (x : Space) :
    newtonPotential ρ x = ∫ y, ρ y / (4 * π * radius (x - y)) := by
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [newtonKernel]
  ring

/-- The potential of a `C²` density is `C²`. -/
theorem contDiff_coulombSolution (hρ : ContDiff ℝ 2 ρ) (hρs : HasCompactSupport ρ) :
    ContDiff ℝ 2 (newtonPotential ρ) :=
  contDiff_newtonPotential (n := 2) hρ hρs

/-- **The solution of Poisson's equation** `-Δφ = ρ`. -/
theorem neg_laplacian_coulombSolution (hρ : ContDiff ℝ 2 ρ) (hρs : HasCompactSupport ρ)
    (x : Space) : -laplacian (newtonPotential ρ) x = ρ x := by
  rw [laplacian_newtonPotential hρ hρs, neg_neg]

/-- The field `E = -∇φ` of the solution satisfies Gauss's law `∇ · E = ρ`. -/
theorem divergence_coulombSolution (hρ : ContDiff ℝ 2 ρ) (hρs : HasCompactSupport ρ)
    (x : Space) : divergence (negGrad (newtonPotential ρ)) x = ρ x := by
  rw [divergence_negGrad, neg_laplacian_coulombSolution hρ hρs]

theorem curl_zero (y : Space) : curl (fun _ => 0) y = 0 := by
  funext i
  fin_cases i <;> simp [curl]

/-- The superposition of Coulomb potentials solves Maxwell's equations for charges at rest. -/
theorem solvesMaxwell_coulombSolution (hρ : ContDiff ℝ 2 ρ) (hρs : HasCompactSupport ρ) :
    SolvesMaxwell (staticCurrent ρ fun _ => 0)
      (staticPotential (newtonPotential ρ) fun _ => 0) := by
  refine (solvesMaxwell_static_iff (contDiff_coulombSolution hρ hρs) contDiff_const).2
    ⟨neg_laplacian_coulombSolution hρ hρs, fun y => ?_⟩
  have h : (curl fun _ : Space => (0 : Space)) = fun _ => 0 := funext curl_zero
  rw [h, curl_zero]

theorem tendsto_radius_cocompact : Tendsto (radius (d := 3)) (cocompact Space) atTop :=
  tendsto_atTop_mono norm_le_radius tendsto_norm_cocompact_atTop

/-- The potential of a compactly supported charge tends to zero at infinity. -/
theorem tendsto_coulombSolution (hρ : Continuous ρ) (hρs : HasCompactSupport ρ) :
    Tendsto (newtonPotential ρ) (cocompact Space) (𝓝 0) := by
  obtain ⟨R, -, hR⟩ := hρs.exists_supportedInRadius
  have h0 : Tendsto (fun x : Space => (2 * π * radius x)⁻¹ * ∫ y, |ρ y|) (cocompact Space)
      (𝓝 0) := by
    rw [← zero_mul (∫ y, |ρ y|)]
    exact (tendsto_radius_cocompact.const_mul_atTop (by positivity)).inv_tendsto_atTop.mul_const _
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [tendsto_radius_cocompact.eventually_ge_atTop (max (2 * R) 1)] with x hx
  exact abs_newtonPotential_le hρ hρs hR ((le_max_left _ _).trans hx)
    (one_pos.trans_le ((le_max_right _ _).trans hx))

end PhysicsMath.Electromagnetism.Electrostatics
