module

public import PhysicsMath.ContinuumMechanics.Foundations.AngularMomentum
public import PhysicsMath.ContinuumMechanics.Foundations.IsotropicResponse
public import PhysicsMath.FluidDynamics.Viscous.NavierStokes

/-!
# The Navier–Stokes equations from the balance laws

## Physical assumptions
- The balance of mass, momentum and angular momentum in every box
  (`ContinuumMechanics/Foundations/Postulates.lean`).
- `IsNewtonianStress` (`Postulates.lean`): beyond the pressure, the stress is a linear function of
  the velocity gradient without a preferred direction.

That the viscous stress has the form `lam (div v) 1 + mu (∇v + ∇vᵀ)` is not assumed. Isotropy leaves
one more term, `kappa (∇v - ∇vᵀ)`, and the balance of angular momentum removes it.

## Main results
- `navierStokes_of_balanceLaws`: a Newtonian fluid that obeys the balance laws solves the continuity
  equation and the Navier–Stokes equation, with two viscosities that depend only on the fluid
- `balanceLaws_iff_solvesNavierStokes`: for the stress `newtonianStress`, the balance laws are
  equivalent to these equations

## References
- L. D. Landau, E. M. Lifshitz, *Fluid Mechanics*, §15
-/

@[expose] public section

open scoped Matrix

namespace PhysicsMath.FluidDynamics.Viscous

open PhysicsMath.ContinuumMechanics PhysicsMath.Mathematics

variable {lam mu : ℝ} {ρ p : ScalarField} {v b : VectorField} {σ : TensorField}
variable {C : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ}

/-- The stress of a Newtonian fluid is symmetric. -/
theorem isSymm_newtonianStress (lam mu : ℝ) (p : ScalarField) (v : VectorField) (x : Event) :
    (newtonianStress lam mu p v x).IsSymm :=
  (Matrix.isSymm_one.smul _).add (isSymm_isotropicStress lam mu _)

/-- For the stress `newtonianStress` and smooth fields, mass, momentum and angular momentum are
balanced in every box if and only if the continuity equation and the Navier–Stokes equation hold. -/
theorem balanceLaws_iff_solvesNavierStokes (hρ : ContDiff ℝ 1 ρ) (hv : ContDiff ℝ 2 v)
    (hp : ContDiff ℝ 1 p) (hb : Continuous b) :
    IsMassConserved ρ v ∧ IsMomentumBalanced ρ v (newtonianStress lam mu p v) b
        ∧ IsAngularMomentumBalanced ρ v (newtonianStress lam mu p v) b
      ↔ SolvesContinuity ρ v ∧ SolvesNavierStokes lam mu ρ v p b := by
  have hv1 : ContDiff ℝ 1 v := hv.of_le one_le_two
  have hσ := contDiff_newtonianStress (lam := lam) (mu := mu) hv hp
  rw [isMassConserved_iff hρ hv1, ← solvesMomentum_iff_solvesNavierStokes hv hp]
  constructor
  · rintro ⟨hc, hm, -⟩
    exact ⟨hc, (isMomentumBalanced_iff hρ hv1 hσ hb ((isMassConserved_iff hρ hv1).2 hc)).1 hm⟩
  · rintro ⟨hc, hm⟩
    have hm' := (isMomentumBalanced_iff hρ hv1 hσ hb ((isMassConserved_iff hρ hv1).2 hc)).2 hm
    exact ⟨hc, hm', (isAngularMomentumBalanced_iff_isSymm hρ hv1 hσ hb hm').2
      (isSymm_newtonianStress lam mu p v)⟩

/-- **The Navier–Stokes equations from the balance laws.** For every linear isotropic law `C` there
are two viscosities `lam` and `mu` such that the following holds for all smooth flows of a fluid with
this law: if mass, momentum and angular momentum are balanced in every box, then the stress is
`-p 1 + lam (div v) 1 + mu (∇v + ∇vᵀ)`, and the flow solves the continuity equation and the
Navier–Stokes equation. -/
theorem navierStokes_of_balanceLaws (hC : IsIsotropicResponse C) :
    ∃ lam mu : ℝ, ∀ (ρ p : ScalarField) (v b : VectorField) (σ : TensorField),
      ContDiff ℝ 1 ρ → ContDiff ℝ 2 v → ContDiff ℝ 1 p → Continuous b →
      IsNewtonianStress C p v σ →
      IsMassConserved ρ v → IsMomentumBalanced ρ v σ b → IsAngularMomentumBalanced ρ v σ b →
        σ = newtonianStress lam mu p v ∧ SolvesContinuity ρ v
          ∧ SolvesNavierStokes lam mu ρ v p b := by
  obtain ⟨lam, mu, kappa, hform⟩ := isIsotropicResponse_iff.1 hC
  refine ⟨lam, mu, fun ρ p v b σ hρ hv hp hb hN hmass hmom hang => ?_⟩
  have hv1 : ContDiff ℝ 1 v := hv.of_le one_le_two
  have happ : ∀ x i j, σ x i j = newtonianStress lam mu p v x i j
      + kappa * (partialDeriv j.succ (fun y => v y i) x
        - partialDeriv i.succ (fun y => v y j) x) := fun x i j => by
    simp only [hN.stress_eq x, hform, newtonianStress, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.transpose_apply, gradient, Matrix.of_apply, smul_eq_mul]
    ring
  have hσ : ∀ i j, ContDiff ℝ 1 fun x => σ x i j := fun i j => by
    simp only [happ]
    exact (contDiff_newtonianStress hv hp i j).add (contDiff_const.mul
      ((contDiff_partialDeriv (n := 1) (contDiff_pi.1 hv i)).sub
        (contDiff_partialDeriv (n := 1) (contDiff_pi.1 hv j))))
  -- the balance of angular momentum makes the stress symmetric, which removes the `kappa` term
  have hsymm := (isAngularMomentumBalanced_iff_isSymm hρ hv1 hσ hb hmom).1 hang
  have hσeq : σ = newtonianStress lam mu p v := by
    funext x
    ext i j
    have h1 := (hsymm x).apply i j
    have h2 := (isSymm_newtonianStress lam mu p v x).apply i j
    rw [happ x i j, happ x j i] at h1
    rw [happ x i j]
    linarith
  subst hσeq
  exact ⟨rfl, (balanceLaws_iff_solvesNavierStokes hρ hv hp hb).1 ⟨hmass, hmom, hang⟩⟩

end PhysicsMath.FluidDynamics.Viscous
