module

public import PhysicsMath.QuantumMechanics.Entropy.Pure
public import PhysicsMath.QuantumMechanics.Information.DataProcessing

/-!
# Holevo's quantity

A sender chooses the letter `x` with probability `p x` and prepares the state `ρ x`. A receiver who
does not know `x` describes the system by the average state `ρ̄ = ∑ p x ρ x`. Holevo's quantity
`χ = S(ρ̄) - ∑ p x S(ρ x)` measures how much the states still tell about the letter. It is
nonnegative, at most the entropy of the letters `H(p)` and at most `log d`, and no physical
operation can increase it. That it bounds the classical information that a measurement can extract
is shown in `HolevoBound`.

Entropies are measured with the natural logarithm, in units of `k_B` (nats). The entropy `H(p)` of
a probability distribution is `entropy` of `StatisticalMechanics/Canonical`.

No physical assumption is added.

## Restriction: finite dimensions
The Hilbert space and the set of letters are finite.

## Main definitions
- `averageState p hp ρ`: `∑ p x ρ x`
- `holevoQuantity p hp ρ`: `χ`

## Main results
- `holevoQuantity_nonneg`
- `holevoQuantity_eq_sum_relativeEntropy`: `χ = ∑ p x D(ρ x ‖ ρ̄)`
- `vonNeumannEntropy_mix_ofState_le`: a mixture of pure states has at most the entropy of its
  weights
- `holevoQuantity_le_entropy`: `χ ≤ H(p)`
- `holevoQuantity_le_log_finrank`: `χ ≤ log d`
- `holevoQuantity_apply_le`: physical operations do not increase `χ`

## References
- A. S. Holevo, *Bounds for the quantity of information transmitted by a quantum communication
  channel*, Probl. Peredachi Inf. **9**, 3 (1973)
- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, §11.3, §12.1
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct ComplexOrder
open Real InnerProductSpace

namespace PhysicsMath.QuantumMechanics.Information

open Foundations Composite MixedStates MixedStates.DensityOperator Channels Entropy
  StatisticalMechanics.Canonical

variable {H K : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  [CompleteSpace K]
variable {κ : Type*} [Fintype κ]

/-- The average state `ρ̄ = ∑ p x ρ x` of the ensemble in which the state `ρ x` is prepared with
probability `p x`: the state seen by someone who does not know `x`. -/
noncomputable def averageState (p : κ → ℝ) (hp : IsDistribution p) (ρ : κ → DensityOperator H) :
    DensityOperator H :=
  mix p hp.nonneg hp.sum_eq_one ρ

/-- **Holevo's quantity** `χ = S(∑ p x ρ x) - ∑ p x S(ρ x)` of an ensemble: how much the states tell
about the letter `x`. Natural logarithm (nats), in units of `k_B`. -/
noncomputable def holevoQuantity (p : κ → ℝ) (hp : IsDistribution p)
    (ρ : κ → DensityOperator H) : ℝ :=
  vonNeumannEntropy (averageState p hp ρ) - ∑ x, p x * vonNeumannEntropy (ρ x)

variable (p : κ → ℝ) (hp : IsDistribution p) (ρ : κ → DensityOperator H)

omit [CompleteSpace H] in
/-- **Holevo's quantity is nonnegative**, by the concavity of the entropy. -/
theorem holevoQuantity_nonneg : 0 ≤ holevoQuantity p hp ρ :=
  sub_nonneg.mpr (sum_mul_vonNeumannEntropy_le_mix p hp.nonneg hp.sum_eq_one ρ)

omit [CompleteSpace H] in
/-- Every state of the ensemble that is prepared with positive probability is supported on the
average state. -/
theorem supportedOn_averageState {x : κ} (hx : 0 < p x) :
    SupportedOn (ρ x) (averageState p hp ρ) := by
  intro v hv
  have h0 : (⟪v, (averageState p hp ρ).op v⟫_ℂ).re
      = ∑ k, p k * (⟪v, (ρ k).op v⟫_ℂ).re := by
    simp only [averageState, mix, _root_.sum_apply, _root_.smul_apply, inner_sum,
      inner_smul_right, Complex.re_sum, Complex.re_ofReal_mul]
  have hnn : ∀ k ∈ Finset.univ, 0 ≤ p k * (⟪v, (ρ k).op v⟫_ℂ).re := fun k _ =>
    mul_nonneg (hp.nonneg k) ((ρ k).isPositive.re_inner_nonneg_right v)
  rw [hv, inner_zero_right, Complex.zero_re, eq_comm, Finset.sum_eq_zero_iff_of_nonneg hnn] at h0
  exact apply_eq_zero_of_re_inner_eq_zero _
    ((mul_eq_zero.mp (h0 x (Finset.mem_univ x))).resolve_left hx.ne')

/-- **Holevo's quantity is the mean relative entropy to the average state**:
`χ = ∑ p x D(ρ x ‖ ρ̄)`. For every `x` with `p x > 0` the state `ρ x` is supported on `ρ̄`
(`supportedOn_averageState`), and the other terms vanish. -/
theorem holevoQuantity_eq_sum_relativeEntropy :
    holevoQuantity p hp ρ = ∑ x, p x * relativeEntropy (ρ x) (averageState p hp ρ) := by
  set σ := averageState p hp ρ with hσ
  have h : ∑ x, p x * (tr ((ρ x).op * CFC.log σ.op)).re = (tr (σ.op * CFC.log σ.op)).re := by
    have h := expectation_mix p hp.nonneg hp.sum_eq_one ρ (CFC.log σ.op)
    exact h.symm
  have hS : vonNeumannEntropy σ = -(tr (σ.op * CFC.log σ.op)).re := vonNeumannEntropy_eq_tr σ
  simp only [relativeEntropy, mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib, h,
    holevoQuantity, ← hσ, hS]
  ring

/-! ### Bounds -/

/-- **A mixture of pure states has at most the entropy of its weights**:
`S(∑ wₖ |ψₖ⟩⟨ψₖ|) ≤ H(w)`. Equality needs orthogonal states. The proof purifies the mixture with
a second system that records `k`. -/
theorem vonNeumannEntropy_mix_ofState_le (w : κ → ℝ) (hw : IsDistribution w) (ψ : κ → State H) :
    vonNeumannEntropy (mix w hw.nonneg hw.sum_eq_one fun k => ofState (ψ k)) ≤ entropy w := by
  classical
  set e := EuclideanSpace.basisFun κ ℂ with he
  set Ψv : H ⊗[ℂ] EuclideanSpace ℂ κ := ∑ k, ((√(w k) : ℂ) • (ψ k).vec) ⊗ₜ[ℂ] e k with hΨv
  have hcontract : ∀ k, (tmulRight (e k)).adjoint Ψv = (√(w k) : ℂ) • (ψ k).vec := fun k => by
    rw [hΨv, map_sum]
    simp only [adjoint_tmulRight_tmul, e.inner_eq_ite, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hinner : ∀ A : H →L[ℂ] H, ⟪Ψv, A.rTensor (EuclideanSpace ℂ κ) Ψv⟫_ℂ
      = ∑ k, (w k : ℂ) * ⟪(ψ k).vec, A (ψ k).vec⟫_ℂ := fun A => by
    conv_lhs => arg 3; rw [hΨv]
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ContinuousLinearMap.rTensor_tmul,
      show (A ((√(w k) : ℂ) • (ψ k).vec)) ⊗ₜ[ℂ] e k
        = tmulRight (e k) (A ((√(w k) : ℂ) • (ψ k).vec)) from rfl,
      ← ContinuousLinearMap.adjoint_inner_left, hcontract, map_smul, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hw.nonneg k)]
  have hnorm : ‖Ψv‖ = 1 := by
    have h := hinner 1
    have hsum : ∑ k, (w k : ℂ) = 1 := by exact_mod_cast hw.sum_eq_one
    have h1 : ∀ k, ⟪(ψ k).vec, (1 : H →L[ℂ] H) (ψ k).vec⟫_ℂ = 1 := fun k => by
      rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K, (ψ k).norm_vec, RCLike.ofReal_one, one_pow]
    simp only [ContinuousLinearMap.rTensor_one, h1, mul_one, hsum] at h
    rw [one_apply_eq_self] at h
    rw [@norm_eq_sqrt_re_inner ℂ, h]
    simp
  set Ψ : State (H ⊗[ℂ] EuclideanSpace ℂ κ) := ⟨Ψv, hnorm⟩ with hΨ
  -- the first part of the purification is the mixture
  have hfst : (mix w hw.nonneg hw.sum_eq_one fun k => ofState (ψ k)) = (ofState Ψ).reducedFst := by
    refine reducedFst_unique _ _ fun A => ?_
    rw [tr_ofState_mul, hΨ]
    change _ = ⟪Ψv, A.rTensor (EuclideanSpace ℂ κ) Ψv⟫_ℂ
    rw [hinner]
    simp only [mix, Finset.sum_mul, smul_mul_assoc, tr_sum, tr_smul, tr_ofState_mul]
  -- the recording system has the outcome probabilities `w`
  have hsnd : outcomeProb (ofState Ψ).reducedSnd e = w := funext fun k => by
    have hQ : (rankOne ℂ (e k) (e k)).lTensor H Ψv
        = ((√(w k) : ℂ) • (ψ k).vec) ⊗ₜ[ℂ] e k := by
      rw [hΨv, map_sum, Finset.sum_eq_single k]
      · rw [ContinuousLinearMap.lTensor_tmul, rankOne_apply, e.inner_eq_one, one_smul]
      · intro j _ hj
        rw [ContinuousLinearMap.lTensor_tmul, rankOne_apply, e.inner_eq_zero hj.symm, zero_smul,
          TensorProduct.tmul_zero]
      · exact fun hk => absurd (Finset.mem_univ k) hk
    rw [outcomeProb_eq_expectation, DensityOperator.expectation, tr_reducedSnd_mul,
      tr_ofState_mul, hΨ]
    change (⟪Ψv, (rankOne ℂ (e k) (e k)).lTensor H Ψv⟫_ℂ).re = w k
    rw [hQ, show ((√(w k) : ℂ) • (ψ k).vec) ⊗ₜ[ℂ] e k
        = tmulRight (e k) ((√(w k) : ℂ) • (ψ k).vec) from rfl,
      ← ContinuousLinearMap.adjoint_inner_left, hcontract, inner_self_eq_norm_sq_to_K, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), (ψ k).norm_vec, mul_one]
    norm_cast
    exact Real.sq_sqrt (hw.nonneg k)
  rw [hfst, vonNeumannEntropy_reducedFst_eq_reducedSnd, ← hsnd]
  exact vonNeumannEntropy_le_entropy_outcomeProb _ _

/-- The entropy of a mixture is at most the entropy of the weights plus the mean entropy:
`S(∑ p x ρ x) ≤ H(p) + ∑ p x S(ρ x)`. -/
theorem vonNeumannEntropy_averageState_le :
    vonNeumannEntropy (averageState p hp ρ)
      ≤ entropy p + ∑ x, p x * vonNeumannEntropy (ρ x) := by
  set w : κ × Fin (Module.finrank ℂ H) → ℝ := fun k => p k.1 * (ρ k.1).eigenvalues k.2 with hw
  have hwd : IsDistribution w :=
    ⟨fun k => mul_nonneg (hp.nonneg _) ((ρ k.1).eigenvalues_nonneg _), by
      simp only [hw, Fintype.sum_prod_type, ← Finset.mul_sum, DensityOperator.sum_eigenvalues,
        mul_one, hp.sum_eq_one]⟩
  set ψ : κ × Fin (Module.finrank ℂ H) → State H :=
    fun k => ⟨(ρ k.1).eigenvectorBasis k.2, (ρ k.1).eigenvectorBasis.norm_eq_one _⟩ with hψ
  have hmix : averageState p hp ρ
      = mix w hwd.nonneg hwd.sum_eq_one fun k => ofState (ψ k) := by
    refine DensityOperator.ext ?_
    simp only [averageState, mix, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    conv_lhs => rw [← sum_rankOne_apply (ρ x).eigenvectorBasis (ρ x).op, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = ((p x * (ρ x).eigenvalues i : ℝ) : ℂ)
      • rankOne ℂ ((ρ x).eigenvectorBasis i) ((ρ x).eigenvectorBasis i)
    rw [(ρ x).op_apply_eigenvectorBasis, map_smul, _root_.smul_apply, smul_smul,
      ← Complex.ofReal_mul]
  have hH : entropy w = entropy p + ∑ x, p x * vonNeumannEntropy (ρ x) := by
    simp only [entropy, vonNeumannEntropy, hw, Fintype.sum_prod_type, negMulLog_mul,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, DensityOperator.sum_eigenvalues,
      one_mul]
  rw [hmix, ← hH]
  exact vonNeumannEntropy_mix_ofState_le w hwd ψ

/-- **Holevo's quantity is at most the entropy of the letters**: `χ ≤ H(p)`. -/
theorem holevoQuantity_le_entropy : holevoQuantity p hp ρ ≤ entropy p :=
  sub_le_iff_le_add.mpr (vonNeumannEntropy_averageState_le p hp ρ)

omit [CompleteSpace H] in
/-- **Holevo's quantity is at most `log d`**, where `d` is the dimension. -/
theorem holevoQuantity_le_log_finrank :
    holevoQuantity p hp ρ ≤ log (Module.finrank ℂ H) :=
  (sub_le_self _ (Finset.sum_nonneg fun x _ =>
    mul_nonneg (hp.nonneg x) (vonNeumannEntropy_nonneg _))).trans
    (vonNeumannEntropy_le_log_finrank _)

/-! ### Physical operations -/

/-- A physical operation maps the average state to the average of the new states. -/
theorem apply_averageState {f : DensityOperator H → DensityOperator K}
    (hf : IsPhysicalOperation f) :
    f (averageState p hp ρ) = averageState p hp fun x => f (ρ x) := by
  obtain ⟨Φ, -, h⟩ := (isPhysicalOperation_iff f).mp hf
  refine DensityOperator.ext ?_
  simp only [averageState, mix, h, map_sum, map_smul]

/-- **No physical operation increases Holevo's quantity.** -/
theorem holevoQuantity_apply_le {f : DensityOperator H → DensityOperator K}
    (hf : IsPhysicalOperation f) :
    holevoQuantity p hp (fun x => f (ρ x)) ≤ holevoQuantity p hp ρ := by
  rw [holevoQuantity_eq_sum_relativeEntropy, holevoQuantity_eq_sum_relativeEntropy p hp ρ,
    ← apply_averageState p hp ρ hf]
  refine Finset.sum_le_sum fun x _ => ?_
  rcases (hp.nonneg x).eq_or_lt with hx | hx
  · simp [← hx]
  · exact mul_le_mul_of_nonneg_left
      (relativeEntropy_apply_le hf (supportedOn_averageState p hp ρ hx)) (hp.nonneg x)

end PhysicsMath.QuantumMechanics.Information
