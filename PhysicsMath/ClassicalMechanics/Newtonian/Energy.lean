module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import PhysicsMath.ClassicalMechanics.Newtonian.Motion

/-!
# Conservation of mechanical energy

## Main results
- `Motion.hasDerivAt_kineticEnergy`: the kinetic energy changes at the rate `⟪F, v⟫` (the power)
- `Motion.energy_eq`: conservation of mechanical energy

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §6
-/

@[expose] public section

open scoped InnerProductSpace

namespace PhysicsMath.ClassicalMechanics.Newtonian.Motion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {S : ConservativeSystem E}

/-- The kinetic energy `m‖v‖²/2`. -/
noncomputable def kineticEnergy (γ : Motion S) (t : ℝ) : ℝ :=
  S.mass / 2 * ⟪γ.velocity t, γ.velocity t⟫_ℝ

/-- The mechanical energy `m‖v‖²/2 + V(x)`. -/
noncomputable def energy (γ : Motion S) (t : ℝ) : ℝ :=
  γ.kineticEnergy t + S.potential (γ.position t)

/-- The kinetic energy changes at the rate `⟪F, v⟫` (the power). -/
theorem hasDerivAt_kineticEnergy (γ : Motion S) (t : ℝ) :
    HasDerivAt γ.kineticEnergy ⟪S.force (γ.position t), γ.velocity t⟫_ℝ t := by
  have hv := γ.hasDerivAt_velocity t
  have h := (hv.inner ℝ hv).const_mul (S.mass / 2)
  have power : S.mass / 2 * (⟪γ.velocity t, γ.acceleration t⟫_ℝ
      + ⟪γ.acceleration t, γ.velocity t⟫_ℝ) = ⟪S.force (γ.position t), γ.velocity t⟫_ℝ := by
    rw [← γ.second_law t, real_inner_smul_left,
      real_inner_comm (γ.acceleration t) (γ.velocity t)]
    ring
  rw [power] at h
  exact h

/-- The potential energy changes at the rate `-⟪F, v⟫`. -/
theorem hasDerivAt_potential (γ : Motion S) (t : ℝ) :
    HasDerivAt (fun s => S.potential (γ.position s))
      (-⟪S.force (γ.position t), γ.velocity t⟫_ℝ) t := by
  have hV := (S.differentiableAt_potential (γ.mem_domain t)).hasGradientAt.hasFDerivAt
  have h := hV.comp_hasDerivAt t (γ.hasDerivAt_position t)
  rw [InnerProductSpace.toDual_apply_apply] at h
  rw [ConservativeSystem.force, inner_neg_left, neg_neg]
  exact h

/-- The time derivative of the mechanical energy is zero. -/
theorem hasDerivAt_energy (γ : Motion S) (t : ℝ) : HasDerivAt γ.energy 0 t := by
  have h := (γ.hasDerivAt_kineticEnergy t).add (γ.hasDerivAt_potential t)
  rw [add_neg_cancel] at h
  exact h

/-- **Conservation of mechanical energy**: the energy is the same at any two times. -/
theorem energy_eq (γ : Motion S) (t₁ t₂ : ℝ) : γ.energy t₁ = γ.energy t₂ :=
  is_const_of_deriv_eq_zero (fun t => (γ.hasDerivAt_energy t).differentiableAt)
    (fun t => (γ.hasDerivAt_energy t).deriv) t₁ t₂

end PhysicsMath.ClassicalMechanics.Newtonian.Motion
