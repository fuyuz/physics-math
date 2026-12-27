module

public import PhysicsMath.ContinuumMechanics.Foundations.Equations
public import PhysicsMath.FluidDynamics.Viscous.Postulates

/-!
# The Navier–Stokes equations

For the stress `-p 1 + isotropicStress lam mu (∇v)` with constant viscosities `lam` and `mu`,
Cauchy's equation of motion is the Navier–Stokes equation.

## Physical assumptions
- The equation of motion `SolvesMomentum` and the stress of a Newtonian fluid in the form
  `newtonianStress`, which satisfies `IsNewtonianStress` (`Postulates.lean`).

## Main results
- `isNewtonianStress`: the stress `newtonianStress` satisfies the postulate
- `solvesMomentum_iff_solvesNavierStokes`:
  `ρ (∂_t v_i + v_j ∂_j v_i) = -∂_i p + mu Δv_i + (lam + mu) ∂_i (div v) + ρ b_i`
- `SolvesNavierStokes.eq_of_incompressible`: the term with `div v` drops out if `div v = 0`
- `divergence_eq_zero_iff_materialDeriv_density`: for a solution of the continuity equation with
  `ρ ≠ 0`, `div v = 0` ↔ `Dρ/Dt = 0`

## Not covered
- Boundaries, shock waves, heat conduction and turbulence.
- The existence of smooth solutions for all times, which is an open problem and plays no role here.

## References
- L. D. Landau, E. M. Lifshitz, *Fluid Mechanics*, §10, §15
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open scoped Matrix

namespace PhysicsMath.FluidDynamics.Viscous

/-- The linear map `G ↦ isotropicStress lam mu G`. `mu` is the shear viscosity, and
`lam + 2 mu / 3` is the bulk viscosity. -/
def viscousResponse (lam mu : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toFun := isotropicStress lam mu
  map_add' G H := by
    simp only [isotropicStress, Matrix.trace_add, Matrix.transpose_add]
    module
  map_smul' c G := by
    simp only [isotropicStress, Matrix.trace_smul, Matrix.transpose_smul, RingHom.id_apply,
      smul_eq_mul]
    module

/-- The viscous stress `isotropicStress` has no preferred direction. -/
theorem isIsotropicResponse_viscousResponse (lam mu : ℝ) :
    IsIsotropicResponse (viscousResponse lam mu) := by
  intro R hR _ G
  have hR' : R * Rᵀ = 1 := mul_eq_one_comm.1 hR
  have htr : (R * G * Rᵀ).trace = G.trace := by
    rw [Matrix.trace_mul_cycle, hR, Matrix.one_mul]
  have htp : (R * G * Rᵀ)ᵀ = R * Gᵀ * Rᵀ := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  change isotropicStress lam mu (R * G * Rᵀ) = R * isotropicStress lam mu G * Rᵀ
  simp only [isotropicStress, htr, htp, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, hR']

/-- The stress `-p 1 + lam (div v) 1 + mu (∇v + ∇vᵀ)` of a Newtonian fluid with the viscosities
`lam` and `mu`. -/
noncomputable def newtonianStress (lam mu : ℝ) (p : ScalarField) (v : VectorField) :
    TensorField :=
  fun x => -(p x) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + isotropicStress lam mu (gradient v x)

/-- `newtonianStress` satisfies the postulate of a Newtonian fluid. -/
theorem isNewtonianStress (lam mu : ℝ) (p : ScalarField) (v : VectorField) :
    IsNewtonianStress (viscousResponse lam mu) p v (newtonianStress lam mu p v) :=
  ⟨isIsotropicResponse_viscousResponse lam mu, fun _ => rfl⟩

/-- The Laplacian `Δf = ∂_j ∂_j f` in space. -/
noncomputable def laplacian (f : ScalarField) (x : Event) : ℝ :=
  ∑ j : Fin 3, partialDeriv j.succ (partialDeriv j.succ f) x

/-- The **Navier–Stokes equation**
`ρ (∂_t v_i + v_j ∂_j v_i) = -∂_i p + mu Δv_i + (lam + mu) ∂_i (div v) + ρ b_i` for a twice
continuously differentiable velocity and a continuously differentiable pressure. -/
structure SolvesNavierStokes (lam mu : ℝ) (ρ : ScalarField) (v : VectorField) (p : ScalarField)
    (b : VectorField) : Prop where
  contDiff_velocity : ContDiff ℝ 2 v
  contDiff_pressure : ContDiff ℝ 1 p
  /-- Mass times acceleration is the force of pressure, viscosity and body force, per volume. -/
  eq : ∀ x i, ρ x * materialDeriv v (fun y => v y i) x
    = -partialDeriv i.succ p x + mu * laplacian (fun y => v y i) x
      + (lam + mu) * partialDeriv i.succ (divergence v) x + ρ x * b x i

variable {lam mu : ℝ} {ρ p : ScalarField} {v b : VectorField}

/-- The component `σ_ij` of `newtonianStress`. -/
theorem newtonianStress_apply (i j : Fin 3) :
    (fun x => newtonianStress lam mu p v x i j) = fun x =>
      (if i = j then -p x + lam * divergence v x else 0)
        + mu * (partialDeriv j.succ (fun y => v y i) x
          + partialDeriv i.succ (fun y => v y j) x) := by
  funext x
  simp only [newtonianStress, isotropicStress, trace_gradient, Matrix.add_apply,
    Matrix.smul_apply, Matrix.transpose_apply, Matrix.one_apply, smul_eq_mul]
  simp only [gradient, Matrix.of_apply]
  split <;> ring

theorem contDiff_partialDeriv_velocity (hv : ContDiff ℝ 2 v) (κ : Fin 4) (i : Fin 3) :
    ContDiff ℝ 1 (partialDeriv κ fun y => v y i) :=
  contDiff_partialDeriv (n := 1) (contDiff_pi.1 hv i)

theorem contDiff_divergence (hv : ContDiff ℝ 2 v) : ContDiff ℝ 1 (divergence v) :=
  ContDiff.sum fun i _ => contDiff_partialDeriv_velocity hv i.succ i

theorem contDiff_newtonianStress (hv : ContDiff ℝ 2 v) (hp : ContDiff ℝ 1 p) (i j : Fin 3) :
    ContDiff ℝ 1 fun x => newtonianStress lam mu p v x i j := by
  rw [newtonianStress_apply]
  refine ContDiff.add ?_ (contDiff_const.mul
    ((contDiff_partialDeriv_velocity hv _ _).add (contDiff_partialDeriv_velocity hv _ _)))
  split
  · exact hp.neg.add (contDiff_const.mul (contDiff_divergence hv))
  · exact contDiff_const

/-- The force per volume of the stress of a Newtonian fluid. -/
theorem tensorDivergence_newtonianStress (hv : ContDiff ℝ 2 v) (hp : ContDiff ℝ 1 p)
    (x : Event) (i : Fin 3) :
    tensorDivergence (newtonianStress lam mu p v) x i
      = -partialDeriv i.succ p x + mu * laplacian (fun y => v y i) x
        + (lam + mu) * partialDeriv i.succ (divergence v) x := by
  have hd : ∀ (κ : Fin 4) (j : Fin 3),
      DifferentiableAt ℝ (partialDeriv κ fun y => v y j) x := fun κ j =>
    (contDiff_partialDeriv_velocity hv κ j).differentiable one_ne_zero x
  have hp' : DifferentiableAt ℝ p x := hp.differentiable one_ne_zero x
  have hdiv : DifferentiableAt ℝ (divergence v) x :=
    (contDiff_divergence hv).differentiable one_ne_zero x
  have hterm : ∀ j : Fin 3, partialDeriv j.succ (fun y => newtonianStress lam mu p v y i j) x
      = (if i = j then -partialDeriv j.succ p x + lam * partialDeriv j.succ (divergence v) x
          else 0)
        + mu * (partialDeriv j.succ (partialDeriv j.succ fun y => v y i) x
          + partialDeriv i.succ (partialDeriv j.succ fun y => v y j) x) := by
    intro j
    have h1 : DifferentiableAt ℝ
        (fun y => if i = j then -p y + lam * divergence v y else 0) x := by
      split
      · exact hp'.neg.add (hdiv.const_mul _)
      · exact differentiableAt_const _
    have h2 : DifferentiableAt ℝ (fun y => partialDeriv j.succ (fun z => v z i) y
        + partialDeriv i.succ (fun z => v z j) y) x := (hd _ _).add (hd _ _)
    rw [newtonianStress_apply, partialDeriv_add h1 (h2.const_mul _),
      partialDeriv_const_mul _ h2, partialDeriv_add (hd _ _) (hd _ _),
      partialDeriv_comm (contDiff_pi.1 hv j) j.succ i.succ]
    congr 1
    split
    · rw [partialDeriv_add (f := fun y => -p y) hp'.neg (hdiv.const_mul _), partialDeriv_neg,
        partialDeriv_const_mul _ hdiv]
    · exact partialDeriv_const _ _ _
  have hsum : ∑ j : Fin 3, partialDeriv i.succ (partialDeriv j.succ fun y => v y j) x
      = partialDeriv i.succ (divergence v) x :=
    (partialDeriv_sum fun j _ => hd j.succ j).symm
  rw [tensorDivergence]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.mul_sum, hsum, laplacian]
  ring

/-- **Navier–Stokes equations**: for a twice continuously differentiable velocity and a continuously
differentiable pressure, Cauchy's equation of motion with the stress of a Newtonian fluid is the
Navier–Stokes equation. -/
theorem solvesMomentum_iff_solvesNavierStokes (hv : ContDiff ℝ 2 v) (hp : ContDiff ℝ 1 p) :
    SolvesMomentum ρ v (newtonianStress lam mu p v) b ↔ SolvesNavierStokes lam mu ρ v p b := by
  constructor
  · intro h
    exact ⟨hv, hp, fun x i => by rw [h.eq x i, tensorDivergence_newtonianStress hv hp]⟩
  · intro h
    exact ⟨hv.of_le one_le_two, contDiff_newtonianStress hv hp,
      fun x i => by rw [h.eq x i, tensorDivergence_newtonianStress hv hp]⟩

/-- The Navier–Stokes equation of an incompressible flow, `div v = 0`:
`ρ (∂_t v_i + v_j ∂_j v_i) = -∂_i p + mu Δv_i + ρ b_i`. -/
theorem SolvesNavierStokes.eq_of_incompressible (h : SolvesNavierStokes lam mu ρ v p b)
    (hdiv : ∀ x, divergence v x = 0) (x : Event) (i : Fin 3) :
    ρ x * materialDeriv v (fun y => v y i) x
      = -partialDeriv i.succ p x + mu * laplacian (fun y => v y i) x + ρ x * b x i := by
  have h0 : divergence v = fun _ => 0 := funext hdiv
  rw [h.eq x i, h0, partialDeriv_const, mul_zero, add_zero]

/-- For a solution of the continuity equation, `Dρ/Dt = -ρ div v`. -/
theorem materialDeriv_density (h : SolvesContinuity ρ v) (x : Event) :
    materialDeriv v ρ x = -(ρ x * divergence v x) := by
  have hρ : DifferentiableAt ℝ ρ x := h.contDiff_density.differentiable one_ne_zero x
  have hvj : ∀ j, DifferentiableAt ℝ (fun y => v y j) x := fun j =>
    (contDiff_pi.1 h.contDiff_velocity j).differentiable one_ne_zero x
  have hprod : ∀ j : Fin 3, partialDeriv j.succ (fun y => ρ y * v y j) x
      = v x j * partialDeriv j.succ ρ x + ρ x * partialDeriv j.succ (fun y => v y j) x := by
    intro j
    simp only [partialDeriv, fderiv_fun_mul hρ (hvj j), _root_.add_apply, _root_.smul_apply,
      smul_eq_mul]
    ring
  have he := h.eq x
  simp only [divergence, hprod, Finset.sum_add_distrib, ← Finset.mul_sum] at he
  simp only [materialDeriv, divergence]
  linear_combination he

/-- **Incompressibility**: for a solution of the continuity equation with a density that is nowhere
zero, the velocity has no divergence exactly if the density of every fluid particle is constant. -/
theorem divergence_eq_zero_iff_materialDeriv_density (h : SolvesContinuity ρ v)
    (hρ : ∀ x, ρ x ≠ 0) :
    (∀ x, divergence v x = 0) ↔ ∀ x, materialDeriv v ρ x = 0 := by
  refine forall_congr' fun x => ?_
  rw [materialDeriv_density h, neg_eq_zero, mul_eq_zero, or_iff_right (hρ x)]

end PhysicsMath.FluidDynamics.Viscous
