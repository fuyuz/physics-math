module

public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import PhysicsMath.ContinuumMechanics.Foundations.Equations

/-!
# The balance of kinetic energy

The balance of kinetic energy of a continuous medium follows from the continuity equation and the
equation of motion, for every stress.

## Physical assumptions
- The continuity equation and the equation of motion, which follow from the balance of mass and
  momentum.

## Main results
- `energy_balance`: `∂_t (½ ρ |v|²) + ∂_j (½ ρ |v|² v_j - v_i σ_ij) = ρ b · v - σ_ij ∂_j v_i`

## References
- M. E. Gurtin, *An Introduction to Continuum Mechanics*, Ch. V
-/

@[expose] public section

open PhysicsMath.Mathematics

namespace PhysicsMath.ContinuumMechanics

variable {ρ : ScalarField} {v b : VectorField} {σ : TensorField}

/-- **Balance of kinetic energy** of a continuous medium: the kinetic energy changes by its flow
with the matter, by the work of the stress on the surface, by the work of the body force and by the
work `σ_ij ∂_j v_i` of the stress inside the medium. -/
theorem energy_balance (hc : SolvesContinuity ρ v) (hm : SolvesMomentum ρ v σ b) (x : Event) :
    partialDeriv 0 (fun y => 1 / 2 * ρ y * ∑ i, v y i ^ 2) x
      + spatialDiv (fun y j => 1 / 2 * ρ y * (∑ i, v y i ^ 2) * v y j - ∑ i, v y i * σ y i j) x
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
  simp only [spatialDiv, materialDeriv, tensorDivergence, hprod, Fin.sum_univ_three]
    at hcx hm0 hm1 hm2
  rw [ht, spatialDiv]
  simp only [hs]
  simp only [gradient, Matrix.of_apply, Fin.sum_univ_three]
  linear_combination (1 / 2 * (v x 0 ^ 2 + v x 1 ^ 2 + v x 2 ^ 2)) * hcx + v x 0 * hm0
    + v x 1 * hm1 + v x 2 * hm2

end PhysicsMath.ContinuumMechanics
