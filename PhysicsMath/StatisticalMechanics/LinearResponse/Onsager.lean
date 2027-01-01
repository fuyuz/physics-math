module

public import PhysicsMath.Mathematics.Antiunitary
public import PhysicsMath.StatisticalMechanics.LinearResponse.FluctuationDissipation

/-!
# Onsager's reciprocal relations

Time reversal is an antiunitary operator `Θ`. If it leaves the Hamiltonian invariant and the
observables `A` and `B` have the signs `η_A` and `η_B` under it, `Θ A Θ⁻¹ = η_A A`, then

`χ_BA(t) = η_A η_B χ_AB(t)`:

the response of `B` to a force on `A` equals, up to the sign, the response of `A` to a force on `B`.
In a magnetic field `M`, time reversal also reverses the field, `Θ H(M) Θ⁻¹ = H(-M)`, and the
relations connect the two systems (**Onsager–Casimir**): `χ_BA(t; M) = η_A η_B χ_AB(t; -M)`.

## Physical assumptions
Equilibrium is the Gibbs state. That the system has a time reversal with the stated properties is a
hypothesis on `H`, `A` and `B`; it is part of the description of the system.

## Main results
- `responseFunction_timeReversal`: the general relation for two Hamiltonians related by `Θ`
- `onsager_casimir`: in the Gibbs states
- `onsager`: with time reversal invariance

## Not covered
Onsager's relations for transport coefficients of infinite systems.

## References
- L. Onsager, *Reciprocal Relations in Irreversible Processes. I.*, Phys. Rev. **37**, 405 (1931);
  **38**, 2265 (1931)
- H. B. G. Casimir, *On Onsager's principle of microscopic reversibility*, Rev. Mod. Phys. **17**,
  343 (1945)
-/

@[expose] public section

open NormedSpace
open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.StatisticalMechanics.LinearResponse

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.QuantumMechanics.MixedStates
open PhysicsMath.QuantumMechanics.Entropy PhysicsMath.Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable {ħ β : ℝ} (Θ : H ≃ₗᵢ⋆[ℂ] H)

omit [CompleteSpace H] in
theorem tr_antiConj (X : H →L[ℂ] H) : tr (antiConj Θ X) = conj (tr X) := trace_antiConj Θ X

variable {H₁ H₂ : Observable H} (hH : ∀ x, Θ ((H₁ : H →L[ℂ] H) x) = (H₂ : H →L[ℂ] H) (Θ x))
include hH

omit [FiniteDimensional ℂ H] in
/-- Time reversal reverses the direction of time: `Θ X(t) Θ⁻¹ = (Θ X Θ⁻¹)(-t)`, with the
evolution of the reversed Hamiltonian. -/
theorem antiConj_freeEvolution (t : ℝ) (X : H →L[ℂ] H) :
    antiConj Θ (freeEvolution ħ H₁ t X) = freeEvolution ħ H₂ (-t : ℝ) (antiConj Θ X) := by
  have h : ∀ c : ℂ, antiConj Θ (exp (c • (H₁ : H →L[ℂ] H)))
      = exp (conj c • (H₂ : H →L[ℂ] H)) := fun c => by
    rw [antiConj_exp, antiConj_smul, antiConj_eq Θ hH]
  have h1 : conj (Complex.I * t / ħ) = Complex.I * ((-t : ℝ) : ℂ) / ħ := by
    rw [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
    push_cast
    ring
  rw [freeEvolution, antiConj_mul, antiConj_mul, h, h, map_neg, h1, freeEvolution]

/-- Time reversal maps the Gibbs state of `H₁` to the Gibbs state of `H₂`. -/
theorem antiConj_gibbsState [Nontrivial H] :
    antiConj Θ (gibbsState H₁ β).op = (gibbsState H₂ β).op := by
  have hexp : antiConj Θ (exp ((-β : ℂ) • (H₁ : H →L[ℂ] H)))
      = exp ((-β : ℂ) • (H₂ : H →L[ℂ] H)) := by
    rw [antiConj_exp, antiConj_smul, antiConj_eq Θ hH, map_neg, Complex.conj_ofReal]
  have h1 := (gibbsState H₁ β).tr_op
  have h2 := (gibbsState H₂ β).tr_op
  rw [gibbsState_op_eq_exp, tr_smul] at h1 h2
  rw [gibbsState_op_eq_exp, gibbsState_op_eq_exp, antiConj_smul, hexp]
  congr 1
  have h3 := congrArg conj h1
  rw [map_mul, map_one, ← tr_antiConj Θ, hexp] at h3
  have h4 : tr (exp ((-β : ℂ) • (H₂ : H →L[ℂ] H))) ≠ 0 := right_ne_zero_of_mul_eq_one h2
  exact mul_right_cancel₀ h4 (h3.trans h2.symm)

/-- **Reciprocity under time reversal**: if `Θ` maps `H₁` to `H₂`, and a state `ρ₁` to a stationary
state `ρ₂` of `H₂`, then `χ_BA(t)` of the first system is `η_A η_B χ_AB(t)` of the second. -/
theorem responseFunction_timeReversal (ρ₁ ρ₂ : DensityOperator H)
    (hρ : antiConj Θ ρ₁.op = ρ₂.op) (hstat : Commute ρ₂.op (H₂ : H →L[ℂ] H))
    (A B : Observable H) (ηA ηB : ℝ)
    (hA : ∀ x, Θ ((A : H →L[ℂ] H) x) = (ηA : ℂ) • (A : H →L[ℂ] H) (Θ x))
    (hB : ∀ x, Θ ((B : H →L[ℂ] H) x) = (ηB : ℂ) • (B : H →L[ℂ] H) (Θ x)) (t : ℝ) :
    responseFunction ħ H₁ ρ₁ (B : H →L[ℂ] H) (A : H →L[ℂ] H) t
      = ηA * ηB * responseFunction ħ H₂ ρ₂ (A : H →L[ℂ] H) (B : H →L[ℂ] H) t := by
  set a : H →L[ℂ] H := (A : H →L[ℂ] H)
  set b : H →L[ℂ] H := (B : H →L[ℂ] H)
  have ha : antiConj Θ a = (ηA : ℂ) • a := antiConj_eq Θ fun x => by rw [hA, smul_apply]
  have hb : antiConj Θ b = (ηB : ℂ) • b := antiConj_eq Θ fun x => by rw [hB, smul_apply]
  set z := tr (ρ₂.op * ⁅freeEvolution ħ H₂ t a, b⁆) with hz
  have hlie : antiConj Θ ⁅freeEvolution ħ H₁ t b, a⁆
      = ((ηA * ηB : ℝ) : ℂ) • ⁅freeEvolution ħ H₂ (-t : ℝ) b, a⁆ := by
    have hsm : freeEvolution ħ H₂ (-t : ℝ) ((ηB : ℂ) • b)
        = (ηB : ℂ) • freeEvolution ħ H₂ (-t : ℝ) b := by
      rw [freeEvolution, freeEvolution, mul_smul_comm, smul_mul_assoc]
    rw [Ring.lie_def, Ring.lie_def, antiConj_sub, antiConj_mul, antiConj_mul,
      antiConj_freeEvolution Θ hH, ha, hb, hsm, Complex.ofReal_mul]
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul, smul_sub]
    rw [mul_comm (ηB : ℂ)]
  have hshift : tr (ρ₂.op * ⁅freeEvolution ħ H₂ (-t : ℝ) b, a⁆) = -z := by
    have h1 : ⁅freeEvolution ħ H₂ (-t : ℝ) b, a⁆
        = freeEvolution ħ H₂ (-t : ℝ) ⁅b, freeEvolution ħ H₂ t a⁆ := by
      rw [freeEvolution_lie, ← freeEvolution_add]
      have : ((-t : ℝ) : ℂ) + (t : ℂ) = 0 := by
        push_cast
        ring
      rw [this, freeEvolution_zero]
    have h2 : ⁅b, freeEvolution ħ H₂ t a⁆ = -⁅freeEvolution ħ H₂ t a, b⁆ := by
      rw [Ring.lie_def, Ring.lie_def, neg_sub]
    rw [h1, tr_mul_freeEvolution ħ H₂ hstat, h2, mul_neg, hz]
    simp [tr]
  have hz' : conj z = -z := by
    rw [hz, ← tr_star, star_mul, ρ₂.isPositive.isSelfAdjoint.star_eq, Ring.lie_def, star_sub,
      star_mul, star_mul, (isSelfAdjoint_freeEvolution ħ H₂ t A).star_eq,
      selfAdjoint.star_val_eq, tr_mul_comm, ← neg_sub (freeEvolution ħ H₂ t a * b), mul_neg]
    simp [tr, a, b]
  have hmain : tr (ρ₁.op * ⁅freeEvolution ħ H₁ t b, a⁆) = ((ηA * ηB : ℝ) : ℂ) * z := by
    have h := tr_antiConj Θ (ρ₁.op * ⁅freeEvolution ħ H₁ t b, a⁆)
    rw [antiConj_mul, hρ, hlie, mul_smul_comm, tr_smul, hshift] at h
    have h' := congrArg conj h
    rw [Complex.conj_conj, map_mul, map_neg, Complex.conj_ofReal, hz', neg_neg] at h'
    exact h'.symm
  rw [responseFunction, responseFunction, hmain, ← hz, ← Complex.re_ofReal_mul]
  congr 1
  ring

/-- **Onsager–Casimir relations**: if time reversal maps `H₁ = H(M)` to `H₂ = H(-M)`, then
`χ_BA(t)` in the Gibbs state of `H₁` is `η_A η_B χ_AB(t)` in the Gibbs state of `H₂`. -/
theorem onsager_casimir [Nontrivial H] (A B : Observable H) (ηA ηB : ℝ)
    (hA : ∀ x, Θ ((A : H →L[ℂ] H) x) = (ηA : ℂ) • (A : H →L[ℂ] H) (Θ x))
    (hB : ∀ x, Θ ((B : H →L[ℂ] H) x) = (ηB : ℂ) • (B : H →L[ℂ] H) (Θ x)) (t : ℝ) :
    responseFunction ħ H₁ (gibbsState H₁ β) (B : H →L[ℂ] H) (A : H →L[ℂ] H) t
      = ηA * ηB
        * responseFunction ħ H₂ (gibbsState H₂ β) (A : H →L[ℂ] H) (B : H →L[ℂ] H) t := by
  refine responseFunction_timeReversal Θ hH _ _ (antiConj_gibbsState Θ hH) ?_ A B ηA ηB hA hB t
  rw [gibbsState_op_eq_exp]
  exact ((Commute.refl (H₂ : H →L[ℂ] H)).smul_left _).exp_left.smul_left _

omit hH in
/-- **Onsager's reciprocal relations**: if the Hamiltonian is invariant under time reversal, then
`χ_BA(t) = η_A η_B χ_AB(t)`. -/
theorem onsager [Nontrivial H] {H₀ : Observable H}
    (hH₀ : ∀ x, Θ ((H₀ : H →L[ℂ] H) x) = (H₀ : H →L[ℂ] H) (Θ x)) (A B : Observable H)
    (ηA ηB : ℝ) (hA : ∀ x, Θ ((A : H →L[ℂ] H) x) = (ηA : ℂ) • (A : H →L[ℂ] H) (Θ x))
    (hB : ∀ x, Θ ((B : H →L[ℂ] H) x) = (ηB : ℂ) • (B : H →L[ℂ] H) (Θ x)) (t : ℝ) :
    responseFunction ħ H₀ (gibbsState H₀ β) (B : H →L[ℂ] H) (A : H →L[ℂ] H) t
      = ηA * ηB
        * responseFunction ħ H₀ (gibbsState H₀ β) (A : H →L[ℂ] H) (B : H →L[ℂ] H) t :=
  onsager_casimir Θ hH₀ A B ηA ηB hA hB t

end PhysicsMath.StatisticalMechanics.LinearResponse
