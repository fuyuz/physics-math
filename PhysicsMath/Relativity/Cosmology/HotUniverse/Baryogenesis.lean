module

public import PhysicsMath.QuantumMechanics.MixedStates.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import PhysicsMath.Mathematics.Antiunitary
public import PhysicsMath.Mathematics.LinearODEUnique
public import PhysicsMath.StatisticalMechanics.LinearResponse.Postulates

/-!
# More matter than antimatter: Sakharov's three conditions

Quantum mechanics with finitely many states; `B` is the operator of the baryon number, and `H(t)`
may depend on time. (1) If `[H(t), B] = 0`, `⟨B⟩` is constant. (2) If a unitary `C` (charge
conjugation, or this together with parity) commutes with `H(t)`, `C B C⁻¹ = -B`, and the initial
state is invariant under `C`, then `⟨B⟩ = 0` for ever, also if `B` is not conserved. (3) If an
antiunitary `Θ` (CPT) commutes with `H` and `Θ B Θ⁻¹ = -B`, then `tr (e^{-βH} B) = 0`: in
equilibrium there is no asymmetry, even if `B` is not conserved and `C` and `CP` are broken. For
decays out of equilibrium, a particle and its antiparticle give a nonzero mean baryon number only
if the two decay probabilities differ and the two final states have different baryon numbers.

## Physical assumptions
- The von Neumann equation (`IsVonNeumannEvolution`, `LinearResponse/Postulates.lean`).

## Inputs
Finitely many states; the symmetries and their action on `B`; the branching probabilities of the
decays.

## Main definitions
- `expectationValue`, `pairBaryonNumber`

## Main results
- `expectationValue_eq_of_commute`
- `expectationValue_eq_zero_of_symmetry`
- `trace_exp_mul_eq_zero_of_antiunitary`
- `pairBaryonNumber_eq`, `pairBaryonNumber_eq_zero_iff`

## Not covered
A quantum field theory with its baryon number and CPT theorem; sphalerons. The size of the
asymmetry in the decays of heavy neutrinos is in `ParticlePhysics/Leptogenesis/`.

## References
- A. D. Sakharov, *Violation of CP invariance, C asymmetry, and baryon asymmetry of the universe*
  (1967), reprinted in Sov. Phys. Usp. 34, 392 (1991)
-/

@[expose] public section

open NormedSpace PhysicsMath.Mathematics PhysicsMath.StatisticalMechanics.LinearResponse
  PhysicsMath.QuantumMechanics.Foundations PhysicsMath.QuantumMechanics.MixedStates
open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.Relativity.Cosmology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The expectation value `tr (ρ B)`, for finitely many states. -/
noncomputable def expectationValue [_finite : FiniteDimensional ℂ H] (ρ B : H →L[ℂ] H) : ℂ :=
  LinearMap.trace ℂ H (ρ * B : H →L[ℂ] H)

variable [FiniteDimensional ℂ H] [CompleteSpace H]
variable {ħ : ℝ} {Ham : ℝ → Observable H} {ρ : ℝ → H →L[ℂ] H} {B : H →L[ℂ] H}

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
private theorem trace_mul_comm' (X Y : H →L[ℂ] H) :
    LinearMap.trace ℂ H (X * Y : H →L[ℂ] H) = LinearMap.trace ℂ H (Y * X : H →L[ℂ] H) :=
  LinearMap.trace_mul_comm ℂ (X : H →ₗ[ℂ] H) Y

omit [FiniteDimensional ℂ H] in
/-- The derivative of `ρ` from the von Neumann equation. -/
private theorem hasDerivAt_state (h : IsVonNeumannEvolution ħ Ham ρ) (t : ℝ) :
    HasDerivAt ρ ((Complex.I * ħ)⁻¹ • ⁅(Ham t : H →L[ℂ] H), ρ t⁆) t := by
  have hħ : Complex.I * ħ ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 h.hbar_pos.ne')
  rw [← h.vonNeumann t, inv_smul_smul₀ hħ]
  exact (h.differentiable t).hasDerivAt

/-- **First condition**: without a reaction that changes the baryon number, `[H(t), B] = 0`,
`⟨B⟩` is constant. -/
theorem expectationValue_eq_of_commute (h : IsVonNeumannEvolution ħ Ham ρ)
    (hB : ∀ t, Commute (Ham t : H →L[ℂ] H) B) (t₁ t₂ : ℝ) :
    expectationValue (ρ t₁) B = expectationValue (ρ t₂) B := by
  have hd : ∀ t, HasDerivAt (fun t => expectationValue (ρ t) B) 0 t := fun t => by
    have h1 := ((traceCLM (H := H)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_state h t).mul_const B)
    have e : (fun t => expectationValue (ρ t) B)
        = (traceCLM (H := H)).restrictScalars ℝ ∘ fun y => ρ y * B := by
      funext s
      rw [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars', traceCLM_apply,
        expectationValue, tr]
    rw [e]
    refine h1.congr_deriv ?_
    have h2 : LinearMap.trace ℂ H ((Ham t : H →L[ℂ] H) * ρ t * B : H →L[ℂ] H)
        = LinearMap.trace ℂ H (ρ t * (Ham t : H →L[ℂ] H) * B : H →L[ℂ] H) := by
      rw [mul_assoc, trace_mul_comm', mul_assoc (ρ t), mul_assoc (ρ t), (hB t).eq]
    rw [ContinuousLinearMap.coe_restrictScalars', traceCLM_apply, tr, smul_mul_assoc,
      ContinuousLinearMap.toLinearMap_smul, map_smul,
      Ring.lie_def, sub_mul, ContinuousLinearMap.toLinearMap_sub, map_sub, h2, sub_self, smul_zero]
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t₁ t₂

/-- **Second condition**: if a unitary `C` commutes with `H(t)`, reverses `B` and leaves the initial
state invariant, then `⟨B⟩ = 0` at all times. -/
theorem expectationValue_eq_zero_of_symmetry (h : IsVonNeumannEvolution ħ Ham ρ)
    (C : H ≃ₗᵢ[ℂ] H) (hH : ∀ t x, C ((Ham t : H →L[ℂ] H) x) = (Ham t : H →L[ℂ] H) (C x))
    (hB : ∀ x, C (B x) = -B (C x)) (h0 : ∀ x, C (ρ 0 x) = ρ 0 (C x)) (t : ℝ) :
    expectationValue (ρ t) B = 0 := by
  set U : H →L[ℂ] H := (C.toContinuousLinearEquiv : H →L[ℂ] H) with hU
  set V : H →L[ℂ] H := (C.symm.toContinuousLinearEquiv : H →L[ℂ] H) with hV
  have hVU : V * U = 1 := by
    ext x
    simp [hU, hV]
  have hUV : U * V = 1 := by
    ext x
    simp [hU, hV]
  have hUH : ∀ t, U * (Ham t : H →L[ℂ] H) = (Ham t : H →L[ℂ] H) * U := fun t => by
    ext x
    simpa [hU] using hH t x
  have hHV : ∀ t, (Ham t : H →L[ℂ] H) * V = V * (Ham t : H →L[ℂ] H) := fun t => by
    calc (Ham t : H →L[ℂ] H) * V = V * U * (Ham t : H →L[ℂ] H) * V := by rw [hVU, one_mul]
      _ = V * (Ham t : H →L[ℂ] H) * (U * V) := by
        rw [mul_assoc V U, hUH]
        simp only [mul_assoc]
      _ = V * (Ham t : H →L[ℂ] H) := by rw [hUV, mul_one]
  -- the transformed state solves the same equation
  set A : ℝ → (H →L[ℂ] H) →L[ℝ] (H →L[ℂ] H) := fun t =>
    ((Complex.I * ħ)⁻¹ • (ContinuousLinearMap.mul ℂ (H →L[ℂ] H) (Ham t : H →L[ℂ] H)
      - (ContinuousLinearMap.mul ℂ (H →L[ℂ] H)).flip (Ham t : H →L[ℂ] H))).restrictScalars ℝ
    with hA
  have hAapp : ∀ t X, A t X = (Complex.I * ħ)⁻¹ • ⁅(Ham t : H →L[ℂ] H), X⁆ := fun t X => by
    simp [hA, Ring.lie_def]
  have hAc : Continuous A := by
    have hc := h.continuous_ham
    exact (ContinuousLinearMap.restrictScalarsL ℂ (H →L[ℂ] H) (H →L[ℂ] H) ℝ ℝ).continuous.comp
      ((((ContinuousLinearMap.mul ℂ (H →L[ℂ] H)).continuous.comp hc).sub
        ((ContinuousLinearMap.mul ℂ (H →L[ℂ] H)).flip.continuous.comp hc)).const_smul
          (Complex.I * ħ)⁻¹)
  have hρ : ∀ t, HasDerivAt ρ (A t (ρ t)) t := fun t => by
    rw [hAapp]
    exact hasDerivAt_state h t
  have hσ : ∀ t, HasDerivAt (fun t => U * ρ t * V) (A t (U * ρ t * V)) t := fun t => by
    refine (((hasDerivAt_state h t).const_mul U).mul_const V).congr_deriv ?_
    rw [hAapp, mul_smul_comm, smul_mul_assoc, Ring.lie_def, Ring.lie_def, mul_sub, sub_mul]
    congr 2
    · rw [← mul_assoc U, hUH]
      simp only [mul_assoc]
    · simp only [mul_assoc]
      rw [hHV]
  have h00 : U * ρ 0 * V = ρ 0 := by
    have h1 : U * ρ 0 = ρ 0 * U := by
      ext x
      simpa [hU] using h0 x
    rw [h1, mul_assoc, hUV, mul_one]
  have hinv : (fun t => U * ρ t * V) = ρ := eq_of_hasDerivAt_linear hAc hσ hρ h00
  have hUBV : U * B * V = -B := by
    ext x
    have := hB (C.symm x)
    rw [C.apply_symm_apply] at this
    simpa [hU, hV] using this
  have key : expectationValue (ρ t) B = -expectationValue (ρ t) B := by
    have h1 : U * ρ t * V * (U * B * V) = U * (ρ t * B * V) := by
      simp only [mul_assoc]
      rw [← mul_assoc V U, hVU, one_mul]
    have h2 : LinearMap.trace ℂ H (U * (ρ t * B * V) : H →L[ℂ] H)
        = expectationValue (ρ t) B := by
      rw [trace_mul_comm', mul_assoc, hVU, mul_one, expectationValue]
    have h3 : U * ρ t * V = ρ t := congrFun hinv t
    rw [h3, hUBV] at h1
    rw [← h1] at h2
    rw [mul_neg, ContinuousLinearMap.toLinearMap_neg, map_neg] at h2
    rw [expectationValue] at h2 ⊢
    exact h2.symm
  exact self_eq_neg.1 key

/-- **Third condition**: if an antiunitary `Θ` commutes with `H` and reverses `B`, then
`tr (e^{-βH} B) = 0`: in equilibrium there is no asymmetry. -/
theorem trace_exp_mul_eq_zero_of_antiunitary (Θ : H ≃ₗᵢ⋆[ℂ] H) (Ham B : Observable H) (β : ℝ)
    (hH : ∀ x, Θ ((Ham : H →L[ℂ] H) x) = (Ham : H →L[ℂ] H) (Θ x))
    (hB : ∀ x, Θ ((B : H →L[ℂ] H) x) = -(B : H →L[ℂ] H) (Θ x)) :
    expectationValue (exp ((-β : ℂ) • (Ham : H →L[ℂ] H))) (B : H →L[ℂ] H) = 0 := by
  set X : H →L[ℂ] H := exp ((-β : ℂ) • (Ham : H →L[ℂ] H)) with hX
  have hΘX : antiConj Θ X = X := by
    rw [hX, antiConj_exp, antiConj_smul, antiConj_eq Θ hH, map_neg, Complex.conj_ofReal]
  have hΘB : antiConj Θ (B : H →L[ℂ] H) = -(B : H →L[ℂ] H) :=
    antiConj_eq Θ (Y := -(B : H →L[ℂ] H)) hB
  have h1 := trace_antiConj Θ (X * (B : H →L[ℂ] H))
  rw [antiConj_mul, hΘX, hΘB, mul_neg, ContinuousLinearMap.toLinearMap_neg, map_neg] at h1
  -- the trace is real
  have hsa : IsSelfAdjoint X := by
    rw [hX]
    refine IsSelfAdjoint.exp (IsSelfAdjoint.smul ?_ Ham.2)
    rw [isSelfAdjoint_iff, star_neg, Complex.star_def, Complex.conj_ofReal]
  have h2 : conj (LinearMap.trace ℂ H (X * (B : H →L[ℂ] H) : H →L[ℂ] H))
      = LinearMap.trace ℂ H (X * (B : H →L[ℂ] H) : H →L[ℂ] H) := by
    have h3 : LinearMap.adjoint ((X * (B : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H)
        = (((B : H →L[ℂ] H) * X : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
      rw [LinearMap.adjoint_eq_toCLM_adjoint]
      have : ContinuousLinearMap.adjoint (X * (B : H →L[ℂ] H)) = (B : H →L[ℂ] H) * X := by
        rw [← ContinuousLinearMap.star_eq_adjoint, star_mul, hsa.star_eq, B.2.star_eq]
      exact congrArg _ this
    set T : H →ₗ[ℂ] H := ((X * (B : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H) with hT
    have h4 : LinearMap.trace ℂ H (LinearMap.adjoint T) = conj (LinearMap.trace ℂ H T) := by
      set b := stdOrthonormalBasis ℂ H
      rw [LinearMap.trace_eq_sum_inner _ b, LinearMap.trace_eq_sum_inner _ b, map_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [LinearMap.adjoint_inner_right, inner_conj_symm]
    rw [h3, trace_mul_comm' (B : H →L[ℂ] H) X] at h4
    exact h4.symm
  rw [h2] at h1
  rw [expectationValue]
  exact self_eq_neg.1 h1.symm

/-! ### Decays out of equilibrium -/

/-- The mean baryon number produced by one decay of `X` and one of its antiparticle: `X` decays
into states of baryon number `b₁` (probability `r`) and `b₂` (`1 - r`), the antiparticle into `-b₁`
(`r̄`) and `-b₂` (`1 - r̄`). -/
def pairBaryonNumber (r rbar b₁ b₂ : ℝ) : ℝ :=
  r * b₁ + (1 - r) * b₂ + (rbar * -b₁ + (1 - rbar) * -b₂)

/-- A pair gives on average `(r - r̄)(b₁ - b₂)`. -/
theorem pairBaryonNumber_eq (r rbar b₁ b₂ : ℝ) :
    pairBaryonNumber r rbar b₁ b₂ = (r - rbar) * (b₁ - b₂) := by
  unfold pairBaryonNumber
  ring

/-- There is an asymmetry exactly if `r ≠ r̄` (`C` and `CP` are broken) and `b₁ ≠ b₂` (the baryon
number is not conserved). -/
theorem pairBaryonNumber_eq_zero_iff (r rbar b₁ b₂ : ℝ) :
    pairBaryonNumber r rbar b₁ b₂ = 0 ↔ r = rbar ∨ b₁ = b₂ := by
  rw [pairBaryonNumber_eq, mul_eq_zero, sub_eq_zero, sub_eq_zero]

end PhysicsMath.Relativity.Cosmology
