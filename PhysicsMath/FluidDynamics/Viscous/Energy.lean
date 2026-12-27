module

public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import PhysicsMath.FluidDynamics.Viscous.NavierStokes

/-!
# Kinetic energy and viscous dissipation

The balance of the kinetic energy of a fluid, and the rate `D` at which viscosity removes kinetic
energy.

The second law of thermodynamics requires that viscosity never turns heat into motion, that is,
`D ≥ 0` for every velocity gradient. This holds exactly if `mu ≥ 0` and `3 lam + 2 mu ≥ 0`
(`dissipation_nonneg_iff`). The second law itself is **not** formalized here: the condition on the
viscosities is not assumed anywhere, it is only shown to be equivalent to `D ≥ 0`.

## Physical assumptions
- The continuity equation and the equation of motion, with the stress of a Newtonian fluid.

## Main definitions
- `dissipation lam mu G`: `D = ∑ i j, isotropicStress lam mu G i j * G i j`

## Main results
- `energy_balance`: `∂_t (½ ρ |v|²) + ∂_j (½ ρ |v|² v_j - v_i σ_ij) = ρ b · v - σ_ij ∂_j v_i`
- `newtonian_energy_balance`: the right side is `ρ b · v + p div v - D`
- `dissipation_eq`: `D = lam (tr G)² + mu / 2 ∑ i j, (G_ij + G_ji)²`
- `dissipation_nonneg_iff`: `D ≥ 0` for every `G` ↔ `mu ≥ 0 ∧ 3 lam + 2 mu ≥ 0`

## Not covered
- The balance of the total energy, heat and entropy, and so the second law.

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

variable {lam mu : ℝ} {ρ p : ScalarField} {v b : VectorField} {σ : TensorField}

/-- **Balance of kinetic energy** of a continuous medium: the kinetic energy changes by its flow
with the matter, by the work of the stress on the surface, by the work of the body force and by the
work `σ_ij ∂_j v_i` of the stress inside the medium. -/
theorem energy_balance (hc : SolvesContinuity ρ v) (hm : SolvesMomentum ρ v σ b) (x : Event) :
    partialDeriv 0 (fun y => 1 / 2 * ρ y * ∑ i, v y i ^ 2) x
      + divergence (fun y j => 1 / 2 * ρ y * (∑ i, v y i ^ 2) * v y j - ∑ i, v y i * σ y i j) x
      = ρ x * ∑ i, b x i * v x i - ∑ i, ∑ j, σ x i j * gradient v x i j := by
  have hρ := (hc.contDiff_density.differentiable one_ne_zero x).hasFDerivAt
  have hv : ∀ i, HasFDerivAt (fun y => v y i) (fderiv ℝ (fun y => v y i) x) x := fun i =>
    ((contDiff_pi.1 hm.contDiff_velocity i).differentiable one_ne_zero x).hasFDerivAt
  have hσ : ∀ i j, HasFDerivAt (fun y => σ y i j) (fderiv ℝ (fun y => σ y i j) x) x :=
    fun i j => ((hm.contDiff_stress i j).differentiable one_ne_zero x).hasFDerivAt
  have he := (hρ.const_mul (1 / 2 : ℝ)).mul
    (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (hv i).pow 2)
  have hf := fun j : Fin 3 => (he.mul (hv j)).sub
    (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (hv i).mul (hσ i j))
  have ht : partialDeriv 0 (fun y => 1 / 2 * ρ y * ∑ i, v y i ^ 2) x
      = 1 / 2 * partialDeriv 0 ρ x * ∑ i, v x i ^ 2
        + ρ x * ∑ i, v x i * partialDeriv 0 (fun y => v y i) x := by
    unfold partialDeriv
    erw [he.fderiv]
    simp [Fin.sum_univ_three]
    ring
  have hs : ∀ j : Fin 3, partialDeriv j.succ
        (fun y => 1 / 2 * ρ y * (∑ i, v y i ^ 2) * v y j - ∑ i, v y i * σ y i j) x
      = (1 / 2 * partialDeriv j.succ ρ x * ∑ i, v x i ^ 2
          + ρ x * ∑ i, v x i * partialDeriv j.succ (fun y => v y i) x) * v x j
        + 1 / 2 * ρ x * (∑ i, v x i ^ 2) * partialDeriv j.succ (fun y => v y j) x
        - ∑ i, (partialDeriv j.succ (fun y => v y i) x * σ x i j
          + v x i * partialDeriv j.succ (fun y => σ y i j) x) := by
    intro j
    unfold partialDeriv
    erw [(hf j).fderiv]
    simp [Fin.sum_univ_three]
    ring
  have hprod : ∀ j : Fin 3, partialDeriv j.succ (fun y => ρ y * v y j) x
      = v x j * partialDeriv j.succ ρ x + ρ x * partialDeriv j.succ (fun y => v y j) x := by
    intro j
    unfold partialDeriv
    erw [(hρ.mul (hv j)).fderiv]
    simp
    ring
  have hcx := hc.eq x
  have hm0 := hm.eq x 0
  have hm1 := hm.eq x 1
  have hm2 := hm.eq x 2
  simp only [divergence, materialDeriv, tensorDivergence, hprod, Fin.sum_univ_three]
    at hcx hm0 hm1 hm2
  rw [ht, divergence]
  simp only [hs]
  simp only [gradient, Matrix.of_apply, Fin.sum_univ_three]
  linear_combination (1 / 2 * (v x 0 ^ 2 + v x 1 ^ 2 + v x 2 ^ 2)) * hcx + v x 0 * hm0
    + v x 1 * hm1 + v x 2 * hm2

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
