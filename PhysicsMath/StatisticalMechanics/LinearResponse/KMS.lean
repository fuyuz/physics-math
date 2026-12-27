module

public import PhysicsMath.StatisticalMechanics.LinearResponse.Basic

/-!
# The Kubo–Martin–Schwinger condition

In the Gibbs state the correlation functions satisfy `⟨A(t) B⟩ = ⟨B A(t + iħβ)⟩`, where `A(z)` is
the Heisenberg evolution at the complex time `z`. The condition determines the state: a density
operator that satisfies it for all operators is the Gibbs state.

In a finite-dimensional space `z ↦ A(z)` is an entire function, so no conditions on a strip of
analyticity are needed. That is what a thermodynamic limit would require; it is **not covered**.

## Physical assumptions
None; this is a property of the state `e^{-βH}/Z`.

## Main results
- `kms`: the Gibbs state satisfies the condition
- `eq_gibbsState_of_kms`: it is the only state that does
- `differentiable_correlation`: the correlation function is entire in the time

## References
- R. Kubo, J. Phys. Soc. Japan **12**, 570 (1957)
- P. C. Martin, J. Schwinger, Phys. Rev. **115**, 1342 (1959)
-/

@[expose] public section

open NormedSpace InnerProductSpace
open scoped InnerProductSpace

namespace PhysicsMath.StatisticalMechanics.LinearResponse

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.QuantumMechanics.MixedStates
open PhysicsMath.QuantumMechanics.Entropy PhysicsMath.StatisticalMechanics.Canonical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable {ħ : ℝ} (H₀ : Observable H) (β : ℝ)

omit [FiniteDimensional ℂ H] in
/-- Evolution by the imaginary time `iħβ` is conjugation by `e^{-βH}`. -/
theorem freeEvolution_imaginary (hħ : ħ ≠ 0) (X : H →L[ℂ] H) :
    freeEvolution ħ H₀ (Complex.I * ħ * β) X
      = exp ((-β : ℂ) • (H₀ : H →L[ℂ] H)) * X * exp ((β : ℂ) • (H₀ : H →L[ℂ] H)) := by
  have h : (Complex.I * (Complex.I * ħ * β) / ħ : ℂ) = -β := by
    have : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
    field_simp
    rw [Complex.I_sq]
    ring
  rw [freeEvolution, h, neg_neg]

omit [FiniteDimensional ℂ H] in
private theorem exp_neg_mul_exp (c : ℂ) :
    exp ((-c) • (H₀ : H →L[ℂ] H)) * exp (c • (H₀ : H →L[ℂ] H)) = 1 ∧
      exp (c • (H₀ : H →L[ℂ] H)) * exp ((-c) • (H₀ : H →L[ℂ] H)) = 1 := by
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  rw [← exp_add_of_commute (((Commute.refl _).smul_left _).smul_right _),
    ← exp_add_of_commute (((Commute.refl _).smul_left _).smul_right _), ← add_smul, ← add_smul,
    neg_add_cancel, add_neg_cancel, zero_smul, exp_zero]
  exact ⟨rfl, rfl⟩

/-- **KMS condition**: `⟨A(z) B⟩ = ⟨B A(z + iħβ)⟩` in the Gibbs state, for every complex time `z`
and all operators `A` and `B`. -/
theorem kms [Nontrivial H] (hħ : ħ ≠ 0) (A B : H →L[ℂ] H) (z : ℂ) :
    tr ((gibbsState H₀ β).op * (freeEvolution ħ H₀ z A * B))
      = tr ((gibbsState H₀ β).op
        * (B * freeEvolution ħ H₀ (z + Complex.I * ħ * β) A)) := by
  rw [add_comm z, freeEvolution_add, freeEvolution_imaginary H₀ β hħ]
  set X := freeEvolution ħ H₀ z A
  set E := exp ((-β : ℂ) • (H₀ : H →L[ℂ] H)) with hE
  set F := exp ((β : ℂ) • (H₀ : H →L[ℂ] H))
  have hFE : F * E = 1 := (exp_neg_mul_exp H₀ (β : ℂ)).2
  rw [gibbsState_op_eq_exp, ← hE, smul_mul_assoc, smul_mul_assoc, tr_smul, tr_smul]
  congr 1
  have h : E * (B * (E * X * F)) = E * B * E * X * F := by simp only [mul_assoc]
  rw [h, tr_mul_comm (E * B * E * X) F]
  have h' : F * (E * B * E * X) = B * E * X := by
    simp only [← mul_assoc]
    rw [hFE, one_mul]
  rw [h', ← mul_assoc E, tr_mul_comm (E * X), ← mul_assoc B]

/-- **The KMS condition determines the state**: a density operator with
`⟨A B⟩ = ⟨B A(iħβ)⟩` for all `A` and `B` is the Gibbs state. -/
theorem eq_gibbsState_of_kms [Nontrivial H] (hħ : ħ ≠ 0) (ρ : DensityOperator H)
    (h : ∀ A B : H →L[ℂ] H,
      tr (ρ.op * (A * B)) = tr (ρ.op * (B * freeEvolution ħ H₀ (Complex.I * ħ * β) A))) :
    ρ = gibbsState H₀ β := by
  set E := exp ((-β : ℂ) • (H₀ : H →L[ℂ] H)) with hE
  set F := exp ((β : ℂ) • (H₀ : H →L[ℂ] H))
  have hEF : E * F = 1 := (exp_neg_mul_exp H₀ (β : ℂ)).1
  have hFE : F * E = 1 := (exp_neg_mul_exp H₀ (β : ℂ)).2
  have h1 : ∀ B : H →L[ℂ] H, B * ρ.op = F * ρ.op * B * E := by
    intro B
    refine eq_of_tr_mul_eq fun A => ?_
    have h2 := h A B
    rw [freeEvolution_imaginary H₀ β hħ, ← hE] at h2
    have h3 : tr (B * ρ.op * A) = tr (ρ.op * (A * B)) := by
      rw [mul_assoc, tr_mul_comm, mul_assoc]
    have h4 : tr (F * ρ.op * B * E * A) = tr (ρ.op * (B * (E * A * F))) := by
      have : ρ.op * (B * (E * A * F)) = ρ.op * B * E * A * F := by simp only [mul_assoc]
      rw [this, tr_mul_comm _ F]
      simp only [mul_assoc]
    rw [h3, h4, h2]
  set σ := F * ρ.op with hσ
  have hcomm : ∀ C : H →L[ℂ] H, C * σ = σ * C := by
    intro C
    have h2 := h1 (C * F)
    rw [mul_assoc C F, ← hσ, mul_assoc σ, mul_assoc C F, hFE, mul_one] at h2
    exact h2
  obtain ⟨c, hc⟩ : ∃ c : ℂ, σ = c • 1 := by
    set e := energyBasis H₀ (Classical.arbitrary _) with he
    refine ⟨⟪e, σ e⟫_ℂ, ContinuousLinearMap.ext fun x => ?_⟩
    have h2 := congrArg (fun T : H →L[ℂ] H => T e) (hcomm (rankOne ℂ x e))
    simp only [mul_apply_eq_comp, rankOne_apply, map_smul] at h2
    have h3 : ⟪e, e⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, he, (energyBasis H₀).norm_eq_one]
      simp
    rw [h3, one_smul] at h2
    rw [smul_apply, one_apply_eq_self, h2]
  have hρ : ρ.op = c • E := by
    have : E * σ = ρ.op := by rw [hσ, ← mul_assoc, hEF, one_mul]
    rw [← this, hc, mul_smul_comm, mul_one]
  have hg := gibbsState_op_eq_exp H₀ β
  rw [← hE] at hg
  refine DensityOperator.ext ?_
  have h2 := ρ.tr_op
  have h3 := (gibbsState H₀ β).tr_op
  rw [hρ, tr_smul] at h2
  rw [hg, tr_smul] at h3
  have hE0 : tr E ≠ 0 := right_ne_zero_of_mul_eq_one h3
  rw [hρ, hg, mul_right_cancel₀ hE0 (h2.trans h3.symm)]

/-- The correlation function `⟨A(z) B⟩` is an entire function of the complex time `z`. -/
theorem differentiable_correlation (ρ A B : H →L[ℂ] H) :
    Differentiable ℂ fun z => tr (ρ * (freeEvolution ħ H₀ z A * B)) := by
  let trL : (H →L[ℂ] H) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℂ H).comp (ContinuousLinearMap.coeLM ℂ))
  exact trL.differentiable.comp
    (((differentiable_freeEvolution ħ H₀ A).mul_const B).const_mul ρ)

end PhysicsMath.StatisticalMechanics.LinearResponse
