module

public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import PhysicsMath.Elasticity.Linear.StationaryAction

/-!
# The balance of energy

For a solution of the equations of motion the energy per volume, kinetic plus elastic, changes by
the work of the stress on the surface and of the body force.

## Physical assumptions
- The Navier–Cauchy equation `SolvesNavierCauchy`, which follows from stationary action
  (`StationaryAction.lean`).

## Main results
- `SolvesNavierCauchy.energy_balance`:
  `∂_t (½ ρ |∂_t u|² + W) - ∂_j (σ_ij ∂_t u_i) = ρ b · ∂_t u`

## References
- L. D. Landau, E. M. Lifshitz, *Theory of Elasticity*, §2, §22
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics

namespace PhysicsMath.Elasticity.Linear

variable {u b : VectorField} {ρ lam mu : ℝ}

/-- The strain energy of Hooke's law written out in the components of the gradient. -/
theorem hookeEnergy_eq_components (lam mu : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    hookeEnergy lam mu G
      = lam / 2 * (G 0 0 + G 1 1 + G 2 2) ^ 2
        + mu * (G 0 0 ^ 2 + G 1 1 ^ 2 + G 2 2 ^ 2 + (G 0 1 + G 1 0) ^ 2 / 2
          + (G 0 2 + G 2 0) ^ 2 / 2 + (G 1 2 + G 2 1) ^ 2 / 2) := by
  simp only [hookeEnergy, strain, Matrix.trace_fin_three, Matrix.mul_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

/-- The chain rule for the strain energy: `∂_α W = σ_ij ∂_α (∂_j u_i)`. -/
theorem partialDeriv_hookeEnergy (hu : ContDiff ℝ 2 u) (α : Fin 4) (x : Event) :
    partialDeriv α (fun y => hookeEnergy lam mu (gradient u y)) x
      = ∑ i, ∑ j, stress lam mu u x i j * partialDeriv α (fun y => gradient u y i j) x := by
  have h : ∀ i j : Fin 3, HasFDerivAt (fun y => gradient u y i j)
      (fderiv ℝ (fun y => gradient u y i j) x) x := fun i j =>
    ((contDiff_gradient_apply (n := 1) hu i j).differentiable one_ne_zero x).hasFDerivAt
  have hsq : ∀ i j : Fin 3, HasFDerivAt (fun y => (gradient u y i j + gradient u y j i) ^ 2 / 2)
      ((gradient u x i j + gradient u x j i)
        • (fderiv ℝ (fun y => gradient u y i j) x + fderiv ℝ (fun y => gradient u y j i) x)) x := by
    intro i j
    have := (((h i j).fun_add (h j i)).pow 2).mul_const (2⁻¹ : ℝ)
    simp only [← div_eq_mul_inv] at this
    refine this.congr_fderiv ?_
    ext v
    simp only [_root_.smul_apply, _root_.add_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      Nat.add_one_sub_one, pow_one]
    ring
  have hW := ((((((h 0 0).fun_add (h 1 1)).fun_add (h 2 2)).pow 2).const_mul (lam / 2)).fun_add
    (((((((h 0 0).pow 2).fun_add ((h 1 1).pow 2)).fun_add ((h 2 2).pow 2)).fun_add
      (hsq 0 1)).fun_add (hsq 0 2)).fun_add (hsq 1 2) |>.const_mul mu))
  rw [funext fun y => hookeEnergy_eq_components lam mu (gradient u y), partialDeriv, hW.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.add_one_sub_one, pow_one, stress, isotropicStress, Matrix.add_apply, Matrix.smul_apply,
    Matrix.transpose_apply, Matrix.one_apply, Matrix.trace_fin_three, Fin.sum_univ_three,
    Fin.reduceEq, ite_true, ite_false, partialDeriv]
  ring

/-- **Local energy law**: for a solution of the equations of motion
`∂_t (½ ρ |∂_t u|² + W) - ∂_j (σ_ij ∂_t u_i) = ρ b_i ∂_t u_i`. The energy flux is
`-σ_ij ∂_t u_i`. -/
theorem SolvesNavierCauchy.energy_balance (h : SolvesNavierCauchy ρ lam mu b u) (x : Event) :
    partialDeriv 0 (fun y => 1 / 2 * ρ * (∑ i, velocity u y i ^ 2)
        + hookeEnergy lam mu (gradient u y)) x
      - ∑ j : Fin 3, partialDeriv j.succ
          (fun y => ∑ i, stress lam mu u y i j * velocity u y i) x
      = ρ * ∑ i, b x i * velocity u x i := by
  have hu := h.contDiff
  have hv : ∀ i, DifferentiableAt ℝ (fun y => velocity u y i) x := fun i =>
    (contDiff_velocity_component (n := 1) hu i).differentiable one_ne_zero x
  have hg : ∀ i j, DifferentiableAt ℝ (fun y => gradient u y i j) x := fun i j =>
    (contDiff_gradient_apply (n := 1) hu i j).differentiable one_ne_zero x
  have hσ : ∀ i j, DifferentiableAt ℝ (fun y => stress lam mu u y i j) x := fun i j =>
    (contDiff_stress (n := 1) hu i j).differentiable one_ne_zero x
  have hkin : DifferentiableAt ℝ (fun y => 1 / 2 * ρ * (∑ i, velocity u y i ^ 2)) x :=
    (DifferentiableAt.fun_sum fun i _ => (hv i).pow 2).const_mul _
  have hW : DifferentiableAt ℝ (fun y => hookeEnergy lam mu (gradient u y)) x := by
    simp only [hookeEnergy_eq_components]
    exact (((((hg 0 0).add (hg 1 1)).add (hg 2 2)).pow 2).const_mul _).add
      (((((((hg 0 0).pow 2).add ((hg 1 1).pow 2)).add ((hg 2 2).pow 2)).add
        ((((hg 0 1).add (hg 1 0)).pow 2).mul_const _)).add
        ((((hg 0 2).add (hg 2 0)).pow 2).mul_const _)).add
        ((((hg 1 2).add (hg 2 1)).pow 2).mul_const _) |>.const_mul _)
  -- the rate of the kinetic energy is `v_i ρ ∂_t² u_i`
  have hdkin : partialDeriv 0 (fun y => 1 / 2 * ρ * (∑ i, velocity u y i ^ 2)) x
      = ∑ i, velocity u x i * (ρ * partialDeriv 0 (partialDeriv 0 fun y => u y i) x) := by
    have hsq : ∀ i, partialDeriv 0 (fun y => velocity u y i ^ 2) x
        = 2 * velocity u x i * partialDeriv 0 (fun y => velocity u y i) x := by
      intro i
      rw [partialDeriv, ((hv i).hasFDerivAt.pow 2).fderiv]
      simp [partialDeriv]
    have hsqd : ∀ i, DifferentiableAt ℝ (fun y => velocity u y i ^ 2) x := fun i => (hv i).pow 2
    have hsum : DifferentiableAt ℝ (fun y => ∑ i, velocity u y i ^ 2) x :=
      DifferentiableAt.fun_sum fun i _ => hsqd i
    rw [partialDeriv_const_mul _ hsum, partialDeriv_sum fun i _ => hsqd i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h00 : partialDeriv 0 (fun y => velocity u y i) x
        = partialDeriv 0 (partialDeriv 0 fun y => u y i) x := rfl
    rw [hsq, h00]
    ring
  -- the rate of the elastic energy is `σ_ij ∂_j v_i`
  have hdW : partialDeriv 0 (fun y => hookeEnergy lam mu (gradient u y)) x
      = ∑ i, ∑ j : Fin 3,
        stress lam mu u x i j * partialDeriv j.succ (fun y => velocity u y i) x := by
    rw [partialDeriv_hookeEnergy hu]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    exact partialDeriv_comm (contDiff_component hu i) _ _ x
  have hflux : ∀ j : Fin 3, partialDeriv j.succ
        (fun y => ∑ i, stress lam mu u y i j * velocity u y i) x
      = ∑ i, (partialDeriv j.succ (fun y => stress lam mu u y i j) x * velocity u x i
        + stress lam mu u x i j * partialDeriv j.succ (fun y => velocity u y i) x) := by
    intro j
    have hp : ∀ i, DifferentiableAt ℝ (fun y => stress lam mu u y i j * velocity u y i) x :=
      fun i => (hσ i j).mul (hv i)
    rw [partialDeriv_sum fun i _ => hp i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [partialDeriv, fderiv_fun_mul (hσ i j) (hv i)]
    simp only [partialDeriv, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  have heq : ∀ i, ρ * partialDeriv 0 (partialDeriv 0 fun y => u y i) x
      = (∑ j : Fin 3, partialDeriv j.succ (fun y => stress lam mu u y i j) x) + ρ * b x i := by
    intro i
    rw [h.eq x i, ← tensorDivergence_stress hu]
    rfl
  rw [partialDeriv_add hkin hW, hdkin, hdW]
  rw [Finset.sum_congr rfl fun j _ => hflux j]
  simp only [heq, Fin.sum_univ_three]
  ring

end PhysicsMath.Elasticity.Linear
