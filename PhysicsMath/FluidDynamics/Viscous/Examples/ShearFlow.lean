module

public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import PhysicsMath.FluidDynamics.Viscous.NavierStokes

/-!
# Example: plane Couette and Poiseuille flow

Flows in the direction `x₁` whose speed depends only on `x₂`, at a constant density `ρ₀` and without
a body force. They solve the continuity and the Navier–Stokes equations on all of space, so the
postulate of a Newtonian fluid is consistent with a moving fluid.

## Physical assumptions
- The stress of a Newtonian fluid (`newtonianStress`, which satisfies `IsNewtonianStress`).

## Main definitions
- `velocity a k c`: `v₁ = a + k x₂ + c x₂²`
- Couette flow: `v₁ = k x₂` at a constant pressure
- Poiseuille flow: `v₁ = K (h² - x₂²) / (2 mu)` at the pressure `p₀ - K x₁`

## Main results
- `couette_solvesContinuity`, `couette_solvesNavierStokes`, `couette_solvesMomentum`
- `poiseuille_solvesContinuity`, `poiseuille_solvesNavierStokes`, `poiseuille_solvesMomentum`
- `poiseuille_velocity_wall`: the Poiseuille flow is at rest on the planes `x₂ = ±h`

## Not covered
- The walls themselves: boundaries are not part of the theory, the flows fill all of space.
- The stability of these flows: see `FluidDynamics/ShearFlows/Serrin.lean`.

## References
- L. D. Landau, E. M. Lifshitz, *Fluid Mechanics*, §17
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics

namespace PhysicsMath.FluidDynamics.Viscous.ShearFlow

/-- The velocity `(a + k x₂ + c x₂², 0, 0)`. -/
def velocity (a k c : ℝ) : VectorField := fun x => ![a + k * x 2 + c * x 2 ^ 2, 0, 0]

/-- The pressure `p₀ + q x₁`. -/
def pressure (p₀ q : ℝ) : ScalarField := fun x => p₀ + q * x 1

variable (a k c p₀ q ρ₀ lam mu : ℝ)

theorem contDiff_velocity : ContDiff ℝ 2 (velocity a k c) := by
  have h : ContDiff ℝ 2 fun x : Event => x 2 := contDiff_pi.1 contDiff_id (2 : Fin 4)
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact (contDiff_const.add (contDiff_const.mul h)).add (contDiff_const.mul (h.pow 2))
  · exact contDiff_const
  · exact contDiff_const

theorem contDiff_pressure : ContDiff ℝ 1 (pressure p₀ q) :=
  contDiff_const.add (contDiff_const.mul (contDiff_pi.1 contDiff_id (1 : Fin 4)))

theorem partialDeriv_velocity_zero (κ : Fin 4) (x : Event) :
    partialDeriv κ (fun y => velocity a k c y 0) x
      = (k + 2 * c * x 2) * (Pi.single κ 1 : Event) 2 := by
  have hx := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 4) x
  have h := ((hx.const_mul k).const_add a).add ((hx.pow 2).const_mul c)
  change partialDeriv κ (fun y : Event => a + k * y 2 + c * y 2 ^ 2) x = _
  unfold partialDeriv
  erw [h.fderiv]
  simp
  ring

theorem partialDeriv_velocity_one (κ : Fin 4) (x : Event) :
    partialDeriv κ (fun y => velocity a k c y 1) x = 0 :=
  partialDeriv_const κ (0 : ℝ) x

theorem partialDeriv_velocity_two (κ : Fin 4) (x : Event) :
    partialDeriv κ (fun y => velocity a k c y 2) x = 0 :=
  partialDeriv_const κ (0 : ℝ) x

theorem divergence_velocity (x : Event) : spatialDiv (velocity a k c) x = 0 := by
  simp [spatialDiv, Fin.sum_univ_three, partialDeriv_velocity_zero,
    partialDeriv_velocity_one, partialDeriv_velocity_two]

theorem solvesContinuity : SolvesContinuity (fun _ => ρ₀) (velocity a k c) := by
  have hv := (contDiff_velocity a k c).of_le one_le_two
  refine ⟨contDiff_const, hv, fun x => ?_⟩
  have hd : ∀ i, DifferentiableAt ℝ (fun y => velocity a k c y i) x := fun i =>
    (contDiff_pi.1 hv i).differentiable one_ne_zero x
  have h := divergence_velocity a k c x
  simp only [spatialDiv] at h
  simp only [partialDeriv_const, spatialDiv, zero_add, partialDeriv_const_mul ρ₀ (hd _),
    ← Finset.mul_sum, h, mul_zero]

theorem laplacian_velocity_zero (x : Event) :
    spatialLaplacian (fun y => velocity a k c y 0) x = 2 * c := by
  have h : ∀ j : Fin 3, partialDeriv j.succ (fun y => velocity a k c y 0)
      = fun y => (k + 2 * c * y 2) * (Pi.single j.succ 1 : Event) 2 := fun j =>
    funext fun y => partialDeriv_velocity_zero a k c j.succ y
  have hl : HasFDerivAt (fun y : Event => k + 2 * c * y 2)
      ((2 * c) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2) x :=
    ((hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 4) x).const_mul (2 * c)).const_add k
  have h2 : partialDeriv (2 : Fin 4) (fun y : Event => k + 2 * c * y 2) x = 2 * c := by
    unfold partialDeriv
    erw [hl.fderiv]
    simp
  have e : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  simp only [spatialLaplacian, h, Fin.sum_univ_three]
  simp [e, h2]

/-- The shear flow solves the Navier–Stokes equation if the pressure gradient balances the viscous
force, `q = 2 mu c`. -/
theorem solvesNavierStokes (hq : q = 2 * mu * c) :
    SolvesNavierStokes lam mu (fun _ => ρ₀) (velocity a k c) (pressure p₀ q) 0 := by
  refine ⟨contDiff_velocity a k c, contDiff_pressure p₀ q, fun x i => ?_⟩
  have hp : ∀ j : Fin 3, partialDeriv j.succ (pressure p₀ q) x
      = q * (Pi.single j.succ 1 : Event) 1 := by
    intro j
    have h := ((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 4) x).const_mul q).const_add p₀
    unfold partialDeriv pressure
    erw [h.fderiv]
    simp
  have hdiv : spatialDiv (velocity a k c) = fun _ => 0 := funext (divergence_velocity a k c)
  have h1 : (fun y => velocity a k c y 1) = fun _ => 0 := rfl
  have h2 : (fun y => velocity a k c y 2) = fun _ => 0 := rfl
  have hv1 : ∀ y, velocity a k c y 1 = 0 := fun _ => rfl
  have hv2 : ∀ y, velocity a k c y 2 = 0 := fun _ => rfl
  have hl0 : spatialLaplacian (fun _ : Event => (0 : ℝ)) x = 0 := by
    have : ∀ κ : Fin 4, partialDeriv κ (fun _ : Event => (0 : ℝ)) = fun _ => 0 := fun κ =>
      funext fun y => partialDeriv_const κ (0 : ℝ) y
    simp only [spatialLaplacian, this, partialDeriv_const, Finset.sum_const_zero]
  have e : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  rw [hp, hdiv, partialDeriv_const]
  fin_cases i
  · simp only [Fin.zero_eta, materialDeriv, Fin.sum_univ_three, partialDeriv_velocity_zero,
      laplacian_velocity_zero, hv1, hv2, e]
    simp [hq]
    ring
  · simp [materialDeriv, h1, hl0]
  · simp [materialDeriv, h2, hl0]

/-! ### Couette flow -/

/-- **Plane Couette flow** `v₁ = k x₂` solves the continuity equation. -/
theorem couette_solvesContinuity : SolvesContinuity (fun _ => ρ₀) (velocity 0 k 0) :=
  solvesContinuity 0 k 0 ρ₀

/-- **Plane Couette flow** solves the Navier–Stokes equation at a constant pressure. -/
theorem couette_solvesNavierStokes :
    SolvesNavierStokes lam mu (fun _ => ρ₀) (velocity 0 k 0) (pressure p₀ 0) 0 :=
  solvesNavierStokes 0 k 0 p₀ 0 ρ₀ lam mu (by ring)

/-- **Plane Couette flow** solves the equation of motion of a Newtonian fluid. -/
theorem couette_solvesMomentum :
    SolvesMomentum (fun _ => ρ₀) (velocity 0 k 0)
      (newtonianStress lam mu (pressure p₀ 0) (velocity 0 k 0)) 0 :=
  (solvesMomentum_iff_solvesNavierStokes (contDiff_velocity 0 k 0) (contDiff_pressure p₀ 0)).2
    (couette_solvesNavierStokes k p₀ ρ₀ lam mu)

/-! ### Poiseuille flow -/

variable (K h : ℝ)

/-- The velocity of **plane Poiseuille flow**, `v₁ = K (h² - x₂²) / (2 mu)`, driven by the pressure
gradient `-K` between the planes `x₂ = ±h`. -/
noncomputable def poiseuilleVelocity : VectorField :=
  velocity (K * h ^ 2 / (2 * mu)) 0 (-(K / (2 * mu)))

theorem poiseuilleVelocity_apply (x : Event) :
    poiseuilleVelocity mu K h x 0 = K * (h ^ 2 - x 2 ^ 2) / (2 * mu) := by
  simp [poiseuilleVelocity, velocity]
  ring

/-- The Poiseuille flow is at rest on the planes `x₂ = ±h`. -/
theorem poiseuille_velocity_wall (x : Event) (hx : x 2 = h ∨ x 2 = -h) :
    poiseuilleVelocity mu K h x = 0 := by
  have hsq : x 2 ^ 2 = h ^ 2 := by rcases hx with hx | hx <;> simp [hx]
  funext i
  fin_cases i
  · simp [poiseuilleVelocity_apply, hsq]
  · rfl
  · rfl

/-- **Plane Poiseuille flow** solves the continuity equation. -/
theorem poiseuille_solvesContinuity :
    SolvesContinuity (fun _ => ρ₀) (poiseuilleVelocity mu K h) :=
  solvesContinuity _ _ _ ρ₀

/-- **Plane Poiseuille flow** solves the Navier–Stokes equation with the pressure `p₀ - K x₁`. -/
theorem poiseuille_solvesNavierStokes (hmu : mu ≠ 0) :
    SolvesNavierStokes lam mu (fun _ => ρ₀) (poiseuilleVelocity mu K h) (pressure p₀ (-K)) 0 :=
  solvesNavierStokes _ _ _ p₀ (-K) ρ₀ lam mu (by field_simp)

/-- **Plane Poiseuille flow** solves the equation of motion of a Newtonian fluid. -/
theorem poiseuille_solvesMomentum (hmu : mu ≠ 0) :
    SolvesMomentum (fun _ => ρ₀) (poiseuilleVelocity mu K h)
      (newtonianStress lam mu (pressure p₀ (-K)) (poiseuilleVelocity mu K h)) 0 :=
  (solvesMomentum_iff_solvesNavierStokes (contDiff_velocity _ _ _) (contDiff_pressure _ _)).2
    (poiseuille_solvesNavierStokes p₀ ρ₀ lam mu K h hmu)

end PhysicsMath.FluidDynamics.Viscous.ShearFlow
