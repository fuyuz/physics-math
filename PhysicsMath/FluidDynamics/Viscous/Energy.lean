module

public import PhysicsMath.ContinuumMechanics.Foundations.KineticEnergy
public import PhysicsMath.FluidDynamics.Viscous.NavierStokes

/-!
# Kinetic energy and viscous dissipation

The balance of the kinetic energy of a fluid, and the rate `D` at which viscosity removes kinetic
energy.

The second law of thermodynamics requires that viscosity never turns heat into motion, that is,
`D ≥ 0` for every velocity gradient. This holds exactly if `mu ≥ 0` and `3 lam + 2 mu ≥ 0`
(`dissipation_nonneg_iff`). The condition on the viscosities is not assumed anywhere. That it follows
from the second law in every process is shown in `FluidDynamics/HeatConducting/ColemanNoll.lean`.

## Physical assumptions
- The continuity equation and the equation of motion, with the stress of a Newtonian fluid.

## Main definitions
- `dissipation lam mu G`: `D = ∑ i j, isotropicStress lam mu G i j * G i j`

## Main results
- `newtonian_energy_balance`:
  `∂_t (½ ρ |v|²) + ∂_j (½ ρ |v|² v_j - v_i σ_ij) = ρ b · v + p div v - D`
- `dissipation_eq`: `D = lam (tr G)² + mu / 2 ∑ i j, (G_ij + G_ji)²`
- `dissipation_nonneg_iff`: `D ≥ 0` for every `G` ↔ `mu ≥ 0 ∧ 3 lam + 2 mu ≥ 0`

## Not covered
- The balance of the total energy, heat and entropy: see `FluidDynamics/HeatConducting/`.

## References
- L. D. Landau, E. M. Lifshitz, *Fluid Mechanics*, §16, §49
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open scoped Matrix

namespace PhysicsMath.FluidDynamics.Viscous

/-- The **dissipation** `D = ∑ i j, τ_ij G_ij` of the viscous stress `τ` at the velocity
gradient `G`: the kinetic energy per volume and time that viscosity removes. -/
def dissipation (lam mu : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ i, ∑ j, isotropicStress lam mu G i j * G i j

/-- `D = lam (tr G)² + mu / 2 ∑ i j, (G_ij + G_ji)²`. -/
theorem dissipation_eq (lam mu : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    dissipation lam mu G = lam * G.trace ^ 2 + mu / 2 * ∑ i, ∑ j, (G i j + G j i) ^ 2 := by
  simp only [dissipation, isotropicStress, Matrix.trace, Matrix.diag_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.transpose_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_three,
    Fin.reduceEq, ite_true, ite_false]
  ring

/-- The dissipation is never negative exactly if `mu ≥ 0` and `3 lam + 2 mu ≥ 0`. -/
theorem dissipation_nonneg_iff (lam mu : ℝ) :
    (∀ G, 0 ≤ dissipation lam mu G) ↔ 0 ≤ mu ∧ 0 ≤ 3 * lam + 2 * mu := by
  constructor
  · intro h
    constructor
    · have h1 := h !![0, 1, 0; 0, 0, 0; 0, 0, 0]
      rw [dissipation_eq] at h1
      simp [Matrix.trace_fin_three, Fin.sum_univ_three] at h1
      linarith
    · have h1 := h 1
      rw [dissipation_eq] at h1
      simp [Matrix.trace_one, Fin.sum_univ_three, Matrix.one_apply] at h1
      linarith
  · rintro ⟨hmu, hlam⟩ G
    have key : dissipation lam mu G
        = (3 * lam + 2 * mu) / 3 * G.trace ^ 2
          + mu * (2 / 3 * ((G 0 0 - G 1 1) ^ 2 + (G 1 1 - G 2 2) ^ 2 + (G 2 2 - G 0 0) ^ 2)
            + (G 0 1 + G 1 0) ^ 2 + (G 0 2 + G 2 0) ^ 2 + (G 1 2 + G 2 1) ^ 2) := by
      rw [dissipation_eq]
      simp only [Matrix.trace_fin_three, Fin.sum_univ_three]
      ring
    rw [key]
    exact add_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (mul_nonneg hmu (by positivity))

variable {lam mu : ℝ} {ρ p : ScalarField} {v b : VectorField}

/-- **Balance of kinetic energy** of a Newtonian fluid:
`∂_t (½ ρ |v|²) + ∂_j (½ ρ |v|² v_j - v_i σ_ij) = ρ b · v + p div v - D`. -/
theorem newtonian_energy_balance (hc : SolvesContinuity ρ v)
    (hm : SolvesMomentum ρ v (newtonianStress lam mu p v) b) (x : Event) :
    partialDeriv 0 (fun y => 1 / 2 * ρ y * ∑ i, v y i ^ 2) x
      + divergence (fun y j => 1 / 2 * ρ y * (∑ i, v y i ^ 2) * v y j
          - ∑ i, v y i * newtonianStress lam mu p v y i j) x
      = ρ x * ∑ i, b x i * v x i + p x * divergence v x - dissipation lam mu (gradient v x) := by
  have hw : ∑ i, ∑ j, newtonianStress lam mu p v x i j * gradient v x i j
      = -(p x * divergence v x) + dissipation lam mu (gradient v x) := by
    rw [← trace_gradient]
    simp only [newtonianStress, dissipation, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Matrix.trace_fin_three, Fin.sum_univ_three, Fin.reduceEq,
      ite_true, ite_false]
    ring
  rw [energy_balance hc hm, hw]
  ring

end PhysicsMath.FluidDynamics.Viscous
