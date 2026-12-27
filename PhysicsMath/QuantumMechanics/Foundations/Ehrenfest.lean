module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Algebra.Ring.Commute
public import PhysicsMath.QuantumMechanics.Foundations.Postulates

/-!
# Ehrenfest theorem and conservation laws

## Main results
- `IsSchrodingerEvolution.hasDerivAt_inner`: `d/dt ⟨ψ, A ψ⟩ = (i/ħ) ⟨ψ, [H, A] ψ⟩` (Ehrenfest)
- `IsSchrodingerEvolution.expectation_eq_of_commute`: an observable commuting with `H` has a
  constant expectation value
- `IsSchrodingerEvolution.born_eq_of_commute`: the outcome probabilities of a measurement whose
  projections commute with `H` are constant
- `IsSchrodingerEvolution.energy_eq`: conservation of energy

## References
- P. Ehrenfest, *Bemerkung über die angenäherte Gültigkeit der klassischen Mechanik innerhalb der
  Quantenmechanik*, Z. Phys. 45, 455 (1927)
- J. J. Sakurai, *Modern Quantum Mechanics*, §2.2
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.QuantumMechanics.Foundations.IsSchrodingerEvolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ħ : ℝ} {Ham : Observable H} {ψ : ℝ → H}

/-- The Schrödinger equation solved for the time derivative: `dψ/dt = -(i/ħ) H ψ`. -/
theorem hasDerivAt (h : IsSchrodingerEvolution ħ Ham ψ) (t : ℝ) :
    HasDerivAt ψ (-(Complex.I / ħ) • (Ham : H →L[ℂ] H) (ψ t)) t := by
  have hħ : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.hbar_pos.ne'
  have hc : -(Complex.I / ħ) * (Complex.I * ħ) = 1 := by
    field_simp
    rw [Complex.I_sq, neg_neg]
  have heq : -(Complex.I / ħ) • (Ham : H →L[ℂ] H) (ψ t) = deriv ψ t := by
    rw [← h.schrodinger t, smul_smul, hc, one_smul]
  rw [heq]
  exact (h.differentiable t).hasDerivAt

/-- **Ehrenfest theorem**: `d/dt ⟨ψ, A ψ⟩ = (i/ħ) ⟨ψ, [H, A] ψ⟩`. It holds for every bounded
operator `A`, self-adjoint or not. -/
theorem hasDerivAt_inner (h : IsSchrodingerEvolution ħ Ham ψ) (A : H →L[ℂ] H) (t : ℝ) :
    HasDerivAt (fun s => ⟪ψ s, A (ψ s)⟫_ℂ)
      (Complex.I / ħ * ⟪ψ t, ⁅(Ham : H →L[ℂ] H), A⁆ (ψ t)⟫_ℂ) t := by
  have hψ := h.hasDerivAt t
  have hAψ : HasDerivAt (fun s => A (ψ s))
      (A (-(Complex.I / ħ) • (Ham : H →L[ℂ] H) (ψ t))) t :=
    (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hψ
  have hsymm : ∀ x y : H, ⟪(Ham : H →L[ℂ] H) x, y⟫_ℂ = ⟪x, (Ham : H →L[ℂ] H) y⟫_ℂ :=
    fun x y => Ham.2.isSymmetric x y
  have hc : conj (-(Complex.I / ħ)) = Complex.I / ħ := by
    rw [map_neg, map_div₀, Complex.conj_I, Complex.conj_ofReal, neg_div, neg_neg]
  refine (hψ.inner ℂ hAψ).congr_deriv ?_
  rw [map_smul, inner_smul_right, inner_smul_left, hc, hsymm, Ring.lie_def,
    sub_apply, inner_sub_right, mul_apply_eq_comp, mul_apply_eq_comp]
  ring

/-- **Ehrenfest theorem** for expectation values: `d⟨A⟩/dt = (i/ħ) ⟨[H, A]⟩`. For self-adjoint `A`
the right-hand side is real, so taking its real part loses nothing. -/
theorem hasDerivAt_expectation (h : IsSchrodingerEvolution ħ Ham ψ) (A : H →L[ℂ] H) (t : ℝ) :
    HasDerivAt (fun s => expectation A (ψ s))
      (Complex.I / ħ * ⟪ψ t, ⁅(Ham : H →L[ℂ] H), A⁆ (ψ t)⟫_ℂ).re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (h.hasDerivAt_inner A t)

/-- If `A` commutes with the Hamiltonian, `⟨ψ, A ψ⟩` is the same at any two times. -/
theorem inner_eq_of_commute (h : IsSchrodingerEvolution ħ Ham ψ) {A : H →L[ℂ] H}
    (hA : Commute (Ham : H →L[ℂ] H) A) (t₁ t₂ : ℝ) :
    ⟪ψ t₁, A (ψ t₁)⟫_ℂ = ⟪ψ t₂, A (ψ t₂)⟫_ℂ := by
  have h0 : ∀ t, HasDerivAt (fun s => ⟪ψ s, A (ψ s)⟫_ℂ) 0 t := fun t => by
    refine (h.hasDerivAt_inner A t).congr_deriv ?_
    rw [Ring.lie_def, hA.eq, sub_self, zero_apply, inner_zero_right, mul_zero]
  exact is_const_of_deriv_eq_zero (fun t => (h0 t).differentiableAt) (fun t => (h0 t).deriv) t₁ t₂

/-- **Conservation law**: an observable that commutes with the Hamiltonian has a constant
expectation value. -/
theorem expectation_eq_of_commute (h : IsSchrodingerEvolution ħ Ham ψ) {A : H →L[ℂ] H}
    (hA : Commute (Ham : H →L[ℂ] H) A) (t₁ t₂ : ℝ) :
    expectation A (ψ t₁) = expectation A (ψ t₂) :=
  congrArg Complex.re (h.inner_eq_of_commute hA t₁ t₂)

/-- The Born probabilities of a measurement whose projections commute with the Hamiltonian do not
depend on the time at which the measurement is made. -/
theorem born_eq_of_commute {ι : Type*} [Fintype ι] (h : IsSchrodingerEvolution ħ Ham ψ)
    {M : ProjectiveMeasurement H ι} (hM : ∀ i, Commute (Ham : H →L[ℂ] H) (M.proj i))
    {φ₁ φ₂ : State H} {t₁ t₂ : ℝ} (h₁ : φ₁.vec = ψ t₁) (h₂ : φ₂.vec = ψ t₂) {p₁ p₂ : ι → ℝ}
    (hp₁ : IsBornDistribution M φ₁ p₁) (hp₂ : IsBornDistribution M φ₂ p₂) : p₁ = p₂ := by
  funext i
  rw [hp₁.born, hp₂.born, h₁, h₂, M.norm_sq_proj, M.norm_sq_proj]
  exact h.expectation_eq_of_commute (hM i) t₁ t₂

/-- **Conservation of energy**: the expectation value of the Hamiltonian is constant. -/
theorem energy_eq (h : IsSchrodingerEvolution ħ Ham ψ) (t₁ t₂ : ℝ) :
    expectation (Ham : H →L[ℂ] H) (ψ t₁) = expectation (Ham : H →L[ℂ] H) (ψ t₂) :=
  h.expectation_eq_of_commute (Commute.refl _) t₁ t₂

end PhysicsMath.QuantumMechanics.Foundations.IsSchrodingerEvolution
