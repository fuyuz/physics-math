module

public import PhysicsMath.QuantumMechanics.Entropy.Composite
public import PhysicsMath.QuantumMechanics.Entropy.Gibbs

/-!
# Landauer's principle

A system `S` in any state and a reservoir `R` in its Gibbs state, uncorrelated at first, evolve
unitarily together. The **heat** taken up by the reservoir is the change of its mean energy. It
obeys the equality of Reeb and Wolf,

`β ΔQ = S(ρ_S) - S(ρ_S') + I(S':R') + D(ρ_R'‖Gibbs)`,

and therefore `β ΔQ ≥ S(ρ_S) - S(ρ_S')`: lowering the entropy of the system costs heat.

The assumptions are exactly those listed: a product initial state, a Gibbs state of the reservoir
and a unitary evolution. They are hypotheses about the situation and not postulates. The unitary is
arbitrary, so nothing is said about how fast the process runs.

## Erasure
Erasing a maximally mixed qubit, that is, bringing it from `1/2` to a state of entropy `S'`, costs
`β ΔQ ≥ log 2 - S'`. With a finite reservoir the bound `log 2` itself cannot be reached: a positive
definite state of the system stays positive definite (`posDef_reducedFst_evolve`), so the final
state is never exactly pure. A theorem that assumes a pure final state would therefore be empty,
and is not stated.

## Restriction: finite dimensions
System and reservoir are finite-dimensional.

## Main definitions
- `landauerState`: the state `U (ρ_S ⊗ Gibbs) U†`
- `heat`: the change of the mean energy of the reservoir

## Main results
- `beta_mul_heat_eq`: the equality of Reeb and Wolf
- `entropy_sub_le_beta_mul_heat`: **Landauer's principle** `S(ρ_S) - S(ρ_S') ≤ β ΔQ`
- `log_two_sub_le_beta_mul_heat`: erasure of a qubit
- `not_isPure_reducedFst_landauerState`: exact erasure of a full-rank state is impossible

## References
- R. Landauer, *Irreversibility and heat generation in the computing process*, IBM J. Res. Dev.
  **5**, 183 (1961)
- D. Reeb, M. M. Wolf, *An improved Landauer principle with finite-size corrections*,
  New J. Phys. **16**, 103011 (2014)
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct ComplexOrder
open Real InnerProductSpace

namespace PhysicsMath.QuantumMechanics.Entropy

open Foundations Composite MixedStates MixedStates.DensityOperator
  StatisticalMechanics.Canonical

variable {H K : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  [CompleteSpace K] [Nontrivial K]
variable (HamR : Observable K) (β : ℝ) (ρS : DensityOperator H)
  (U : H ⊗[ℂ] K ≃ₗᵢ[ℂ] H ⊗[ℂ] K)

/-- The final state `U (ρ_S ⊗ Gibbs) U†` of system and reservoir. -/
noncomputable def landauerState : DensityOperator (H ⊗[ℂ] K) :=
  unitaryTransform U (tprod ρS (gibbsState HamR β))

/-- The heat taken up by the reservoir: the change of its mean energy. -/
noncomputable def heat : ℝ :=
  (landauerState HamR β ρS U).reducedSnd.expectation (HamR : K →L[ℂ] K)
    - (gibbsState HamR β).expectation (HamR : K →L[ℂ] K)

/-- **The equality of Reeb and Wolf**:
`β ΔQ = S(ρ_S) - S(ρ_S') + I(S':R') + D(ρ_R'‖Gibbs)`. -/
theorem beta_mul_heat_eq :
    β * heat HamR β ρS U
      = vonNeumannEntropy ρS - vonNeumannEntropy (landauerState HamR β ρS U).reducedFst
        + mutualInformation (landauerState HamR β ρS U)
        + relativeEntropy (landauerState HamR β ρS U).reducedSnd (gibbsState HamR β) := by
  have hS : vonNeumannEntropy (landauerState HamR β ρS U)
      = vonNeumannEntropy ρS + vonNeumannEntropy (gibbsState HamR β) := by
    rw [landauerState, vonNeumannEntropy_unitaryTransform, vonNeumannEntropy_tprod]
  rw [mutualInformation, hS, relativeEntropy_gibbsState, vonNeumannEntropy_gibbsState, heat]
  ring

/-- **Landauer's principle**: `S(ρ_S) - S(ρ_S') ≤ β ΔQ`. -/
theorem entropy_sub_le_beta_mul_heat :
    vonNeumannEntropy ρS - vonNeumannEntropy (landauerState HamR β ρS U).reducedFst
      ≤ β * heat HamR β ρS U := by
  rw [beta_mul_heat_eq]
  have h1 := mutualInformation_nonneg (landauerState HamR β ρS U)
  have h2 := relativeEntropy_nonneg (supportedOn_gibbsState HamR β
    (landauerState HamR β ρS U).reducedSnd)
  linarith

/-- **Erasing a maximally mixed qubit** to a state of entropy `S'` costs
`β ΔQ ≥ log 2 - S'`. -/
theorem log_two_sub_le_beta_mul_heat (hmix : ρS.op = (2 : ℂ)⁻¹ • 1) :
    log 2 - vonNeumannEntropy (landauerState HamR β ρS U).reducedFst
      ≤ β * heat HamR β ρS U := by
  -- A state `1/2` has trace `1` only in dimension `2`.
  have hd : Module.finrank ℂ H = 2 := by
    have h := ρS.tr_op
    rw [hmix, tr_smul, tr, ContinuousLinearMap.toLinearMap_one, LinearMap.trace_one,
      inv_mul_eq_one₀ two_ne_zero] at h
    exact_mod_cast h.symm
  have h : vonNeumannEntropy ρS = log 2 := by
    have := (vonNeumannEntropy_eq_log_finrank_iff ρS).mpr (by rw [hd, hmix, Nat.cast_ofNat])
    rwa [hd, Nat.cast_ofNat] at this
  rw [← h]
  exact entropy_sub_le_beta_mul_heat HamR β ρS U

/-! ### Exact erasure is impossible -/

omit [CompleteSpace K] in
/-- A positive definite state stays positive definite under a unitary evolution of the system with
a reservoir in a positive definite state, also after tracing out the reservoir. -/
theorem posDef_reducedFst_evolve {ρR : DensityOperator K}
    (hS : ∀ i, 0 < ρS.eigenvalues i) (hR : ∀ j, 0 < ρR.eigenvalues j) (x : H) (hx : x ≠ 0) :
    0 < (⟪x, (unitaryTransform U (tprod ρS ρR)).reducedFst.op x⟫_ℂ).re := by
  set τ := unitaryTransform U (tprod ρS ρR) with hτ
  have hpos : ∀ w : H ⊗[ℂ] K, w ≠ 0 → 0 < (⟪w, τ.op w⟫_ℂ).re := by
    intro w hw
    refine lt_of_le_of_ne (τ.isPositive.re_inner_nonneg_right w) fun h0 => hw ?_
    have h1 := apply_eq_zero_of_re_inner_eq_zero τ h0.symm
    rw [hτ, unitaryTransform_apply, U.map_eq_zero_iff] at h1
    have h2 : U.symm w = 0 := by
      refine (productEigenbasis ρS ρR).repr.injective (PiLp.ext fun k => ?_)
      have h3 := (tprod ρS ρR).isPositive.isSymmetric (productEigenbasis ρS ρR k) (U.symm w)
      simp only [ContinuousLinearMap.coe_coe] at h3
      rw [h1, inner_zero_right, tprod_apply] at h3
      have key : ∀ (c : ℂ) (a b : H ⊗[ℂ] K), ⟪c • a, b⟫_ℂ = starRingEnd ℂ c * ⟪a, b⟫_ℂ :=
        fun c a b => inner_smul_left a b c
      rw [key, Complex.conj_ofReal, mul_eq_zero, Complex.ofReal_eq_zero] at h3
      rw [OrthonormalBasis.repr_apply_apply, map_zero]
      exact h3.resolve_left (mul_pos (hS _) (hR _)).ne'
    exact U.symm.map_eq_zero_iff.mp h2
  set f := stdOrthonormalBasis ℂ K with hf
  have : Nonempty (Fin (Module.finrank ℂ K)) := nonempty_fin_finrank
  rw [inner_reducedFst τ f, Complex.re_sum]
  refine Finset.sum_pos (fun k _ => hpos _ ?_) Finset.univ_nonempty
  rw [← norm_ne_zero_iff, TensorProduct.norm_tmul, f.norm_eq_one, mul_one]
  exact norm_ne_zero_iff.mpr hx

/-- **Exact erasure is impossible**: a positive definite state of a system of dimension at least
`2` does not become pure by interacting with a finite reservoir in its Gibbs state. -/
theorem not_isPure_reducedFst_landauerState (hd : 1 < Module.finrank ℂ H)
    (hS : ∀ i, 0 < ρS.eigenvalues i) : ¬ (landauerState HamR β ρS U).reducedFst.IsPure := by
  rintro ⟨ψ, hψ⟩
  have hR := eigenvalues_gibbsState_pos HamR β
  obtain ⟨x, hx0, hx⟩ : ∃ x : H, x ≠ 0 ∧ ⟪ψ.vec, x⟫_ℂ = 0 := by
    have hne : (ℂ ∙ ψ.vec)ᗮ ≠ ⊥ := fun h => by
      rw [Submodule.orthogonal_eq_bot_iff] at h
      have h1 : Module.finrank ℂ (ℂ ∙ ψ.vec) ≤ 1 := by
        simpa using finrank_span_le_card ({ψ.vec} : Set H)
      rw [h, finrank_top] at h1
      omega
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hne
    exact ⟨x, hx0, Submodule.mem_orthogonal_singleton_iff_inner_right.mp hx⟩
  have h := posDef_reducedFst_evolve ρS U hS hR x hx0
  rw [landauerState] at hψ
  rw [hψ] at h
  simp [ofState, rankOne_apply, hx] at h

end PhysicsMath.QuantumMechanics.Entropy
