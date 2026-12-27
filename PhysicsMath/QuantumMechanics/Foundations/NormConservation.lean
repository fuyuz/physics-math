module

public import PhysicsMath.QuantumMechanics.Foundations.Ehrenfest

/-!
# Conservation of the norm

The Schrödinger equation preserves the norm of the state vector, so a unit vector stays a unit
vector and the Born rule gives probabilities at every time.

## Main results
- `IsSchrodingerEvolution.norm_eq`: `‖ψ t‖` is the same at any two times
- `IsSchrodingerEvolution.state`: the state at time `t` of a solution that starts normalized
- `IsSchrodingerEvolution.variance_eq_of_commute`: an observable commuting with `H` has a
  constant variance

## References
- J. J. Sakurai, *Modern Quantum Mechanics*, §2.1
-/

@[expose] public section

open scoped InnerProductSpace

namespace PhysicsMath.QuantumMechanics.Foundations.IsSchrodingerEvolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ħ : ℝ} {Ham : Observable H} {ψ : ℝ → H}

/-- **Conservation of the norm**: it is the Ehrenfest theorem for the identity operator. -/
theorem norm_eq (h : IsSchrodingerEvolution ħ Ham ψ) (t₁ t₂ : ℝ) : ‖ψ t₁‖ = ‖ψ t₂‖ := by
  have h1 := h.inner_eq_of_commute (Commute.one_right (Ham : H →L[ℂ] H)) t₁ t₂
  rw [one_apply_eq_self, one_apply_eq_self] at h1
  rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, h1]

/-- The state at time `t` of a solution of the Schrödinger equation that is normalized at time
`0`. -/
def state (h : IsSchrodingerEvolution ħ Ham ψ) (h0 : ‖ψ 0‖ = 1) (t : ℝ) : State H :=
  ⟨ψ t, (h.norm_eq t 0).trans h0⟩

/-- The variance of an observable that commutes with the Hamiltonian is constant along a normalized
solution. -/
theorem variance_eq_of_commute (h : IsSchrodingerEvolution ħ Ham ψ) (h0 : ‖ψ 0‖ = 1)
    (A : Observable H) (hA : Commute (Ham : H →L[ℂ] H) A) (t₁ t₂ : ℝ) :
    variance (A : H →L[ℂ] H) (ψ t₁) = variance (A : H →L[ℂ] H) (ψ t₂) := by
  have hv : ∀ t, variance (A : H →L[ℂ] H) (ψ t)
      = expectation ((A : H →L[ℂ] H) * (A : H →L[ℂ] H)) (ψ t)
        - expectation (A : H →L[ℂ] H) (ψ t) ^ 2 := fun t => variance_eq A (h.state h0 t)
  rw [hv, hv, h.expectation_eq_of_commute hA t₁ t₂,
    h.expectation_eq_of_commute (hA.mul_right hA) t₁ t₂]

end PhysicsMath.QuantumMechanics.Foundations.IsSchrodingerEvolution
