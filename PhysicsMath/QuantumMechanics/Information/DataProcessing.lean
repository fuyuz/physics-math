module

public import PhysicsMath.QuantumMechanics.Entropy.Monotonicity
public import PhysicsMath.QuantumMechanics.Information.Bridges
public import PhysicsMath.QuantumMechanics.Information.Product

/-!
# The data processing inequality

No physical operation can make two states easier to distinguish:
`D(f ρ ‖ f σ) ≤ D(ρ ‖ σ)` for every physical operation `f`, if `ρ` is supported on `σ`. Input and
output may be different systems. Physical operations are those of `Channels/Postulates`
(equivalently, completely positive trace-preserving linear maps); no further assumption is made.

The proof uses Stinespring's theorem: `f` is an isometry `W` into the output system together with an
environment, followed by ignoring the environment. An isometry does not change the relative entropy,
because it can be realised by a unitary operator after adding a system in a fixed state, and
ignoring a part cannot increase it (`Entropy/Monotonicity`).

Entropies are measured with the natural logarithm, in units of `k_B` (nats).

## Restriction: finite dimensions
All Hilbert spaces are finite-dimensional. Operations are deterministic (trace-preserving).

## Main definitions
- `isometryTransform W hW ρ`: the state `W ρ W†` for an isometry `W`

## Main results
- `relativeEntropy_isometryTransform`: `D(W ρ W† ‖ W σ W†) = D(ρ ‖ σ)`
- `exists_isometry_of_isPhysicalOperation`: Stinespring's theorem for states
- `supportedOn_apply`: `f ρ` is supported on `f σ`
- `relativeEntropy_apply_le`: **the data processing inequality**
- `relativeEntropy_apply_eq_of_recovery`: equality for operations that can be undone on both states

## Not covered
Positive trace-preserving maps that are not completely positive, such as the transpose. The
inequality is known to hold for them too (A. Müller-Hermes, D. Reeb, Ann. Henri Poincaré **18**,
1777 (2017)), but the proof here does not reach them. The general equality condition (Petz) is not
proved.

## References
- G. Lindblad, *Completely positive maps and entropy inequalities*, Commun. Math. Phys. **40**,
  147 (1975)
- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, §11.4
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct ComplexOrder

namespace PhysicsMath.QuantumMechanics.Information

open Foundations Composite MixedStates MixedStates.DensityOperator Channels Entropy
  InnerProductSpace

variable {H K : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  [CompleteSpace K]

/-! ### Isometries -/

/-- The state `W ρ W†` of a system that is mapped into a larger one by the isometry `W`
(`W† W = 1`). -/
noncomputable def isometryTransform (W : H →L[ℂ] K) (hW : W.adjoint ∘L W = 1)
    (ρ : DensityOperator H) : DensityOperator K where
  op := W ∘L ρ.op ∘L W.adjoint
  isPositive := ρ.isPositive.conj_adjoint W
  tr_op := by
    have h := tr_adjoint_conj_mul W 1 ρ.op
    have h1 : W.adjoint ∘L (1 : K →L[ℂ] K) ∘L W = 1 := by
      rwa [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
    rw [h1, one_mul, one_mul, ρ.tr_op] at h
    exact h.symm

/-- The support condition is preserved by isometries. -/
theorem supportedOn_isometryTransform (W : H →L[ℂ] K) (hW : W.adjoint ∘L W = 1)
    {ρ σ : DensityOperator H} (h : SupportedOn ρ σ) :
    SupportedOn (isometryTransform W hW ρ) (isometryTransform W hW σ) := by
  intro v hv
  have h1 := congrArg W.adjoint hv
  rw [map_zero] at h1
  change W.adjoint (W (σ.op (W.adjoint v))) = 0 at h1
  rw [← ContinuousLinearMap.comp_apply, hW, one_apply_eq_self] at h1
  change W (ρ.op (W.adjoint v)) = 0
  rw [h _ h1, map_zero]

/-- `log (W σ W†) = W (log σ) W†` for an isometry `W`, also if `σ` does not have full rank, since
`log 0 = 0`. -/
theorem log_isometryTransform (W : H →L[ℂ] K) (hW : W.adjoint ∘L W = 1) (σ : DensityOperator H) :
    CFC.log (isometryTransform W hW σ).op = W ∘L CFC.log σ.op ∘L W.adjoint := by
  have hWW : ∀ x, W.adjoint (W x) = x := fun x => by
    rw [← ContinuousLinearMap.comp_apply, hW, one_apply_eq_self]
  have hsa := (isometryTransform W hW σ).isPositive.isSelfAdjoint
  -- on the range of `W`, in the eigenbasis of `σ`
  have hrange : CFC.log (isometryTransform W hW σ).op ∘L W = W ∘L CFC.log σ.op := by
    refine ContinuousLinearMap.coe_inj.mp (σ.eigenvectorBasis.toBasis.ext fun j => ?_)
    rw [σ.eigenvectorBasis.coe_toBasis]
    have h1 : (isometryTransform W hW σ).op (W (σ.eigenvectorBasis j))
        = (σ.eigenvalues j : ℂ) • W (σ.eigenvectorBasis j) := by
      change W (σ.op (W.adjoint (W (σ.eigenvectorBasis j)))) = _
      rw [hWW, σ.op_apply_eigenvectorBasis, map_smul]
    change CFC.log (isometryTransform W hW σ).op (W (σ.eigenvectorBasis j))
      = W (CFC.log σ.op (σ.eigenvectorBasis j))
    unfold CFC.log
    rw [cfc_apply_eigenvector hsa h1,
      cfc_apply_eigenvector σ.isPositive.isSelfAdjoint (σ.op_apply_eigenvectorBasis j), map_smul]
  refine ContinuousLinearMap.ext fun v => ?_
  -- and it vanishes on the orthogonal complement of the range
  have h0 : (isometryTransform W hW σ).op (v - W (W.adjoint v))
      = ((0 : ℝ) : ℂ) • (v - W (W.adjoint v)) := by
    change W (σ.op (W.adjoint (v - W (W.adjoint v)))) = _
    rw [map_sub W.adjoint, hWW, sub_self, map_zero, map_zero, Complex.ofReal_zero, zero_smul]
  have h1 := cfc_apply_eigenvector hsa h0 Real.log
  unfold CFC.log at hrange ⊢
  rw [Real.log_zero, Complex.ofReal_zero, zero_smul, map_sub, sub_eq_zero] at h1
  exact h1.trans (DFunLike.congr_fun hrange (W.adjoint v))

/-- `Tr (W ρ W† log (W σ W†)) = Tr (ρ log σ)` for an isometry `W`. -/
theorem tr_isometryTransform_mul_log (W : H →L[ℂ] K) (hW : W.adjoint ∘L W = 1)
    (ρ σ : DensityOperator H) :
    tr ((isometryTransform W hW ρ).op * CFC.log (isometryTransform W hW σ).op)
      = tr (ρ.op * CFC.log σ.op) := by
  have h : W.adjoint ∘L CFC.log (isometryTransform W hW σ).op ∘L W = CFC.log σ.op := by
    rw [log_isometryTransform]
    refine ContinuousLinearMap.ext fun x => ?_
    have hWW : ∀ x, W.adjoint (W x) = x := fun x => by
      rw [← ContinuousLinearMap.comp_apply, hW, one_apply_eq_self]
    simp only [ContinuousLinearMap.comp_apply, hWW]
  rw [← h]
  have h2 := tr_adjoint_conj_mul W (CFC.log (isometryTransform W hW σ).op) ρ.op
  rw [tr_mul_comm ρ.op, h2, tr_mul_comm]
  rfl

/-- **An isometry does not change the entropy.** -/
theorem vonNeumannEntropy_isometryTransform (W : H →L[ℂ] K) (hW : W.adjoint ∘L W = 1)
    (ρ : DensityOperator H) :
    vonNeumannEntropy (isometryTransform W hW ρ) = vonNeumannEntropy ρ := by
  rw [vonNeumannEntropy_eq_tr, vonNeumannEntropy_eq_tr, tr_isometryTransform_mul_log]

/-- **An isometry does not change the relative entropy**: `D(W ρ W† ‖ W σ W†) = D(ρ ‖ σ)`. -/
theorem relativeEntropy_isometryTransform (W : H →L[ℂ] K) (hW : W.adjoint ∘L W = 1)
    (ρ σ : DensityOperator H) :
    relativeEntropy (isometryTransform W hW ρ) (isometryTransform W hW σ)
      = relativeEntropy ρ σ := by
  rw [relativeEntropy, relativeEntropy, vonNeumannEntropy_isometryTransform,
    tr_isometryTransform_mul_log]

/-! ### Physical operations -/

/-- **Stinespring's theorem for states**: a physical operation is an isometry into the output system
together with an environment, followed by ignoring the environment. -/
theorem exists_isometry_of_isPhysicalOperation {f : DensityOperator H → DensityOperator K}
    (hf : IsPhysicalOperation f) :
    ∃ (n : ℕ) (W : H →L[ℂ] K ⊗[ℂ] Anc n) (hW : W.adjoint ∘L W = 1),
      ∀ ρ, f ρ = (isometryTransform W hW ρ).reducedFst := by
  obtain ⟨Φ, hΦ, hf⟩ := (isPhysicalOperation_iff f).mp hf
  obtain ⟨n, W, hW, h⟩ := (isChannel_iff_isometry Φ).mp hΦ
  refine ⟨n, W, hW, fun ρ => DensityOperator.ext ?_⟩
  rw [hf, h, ← partialTrace_op]
  rfl

/-- **The support condition is preserved by physical operations**: if `ρ` is supported on `σ`, then
`f ρ` is supported on `f σ`. -/
theorem supportedOn_apply {f : DensityOperator H → DensityOperator K} (hf : IsPhysicalOperation f)
    {ρ σ : DensityOperator H} (h : SupportedOn ρ σ) : SupportedOn (f ρ) (f σ) := by
  obtain ⟨n, W, hW, hf⟩ := exists_isometry_of_isPhysicalOperation hf
  rw [hf, hf]
  exact supportedOn_reducedFst (supportedOn_isometryTransform W hW h)

/-- **The data processing inequality**: no physical operation increases the relative entropy,
`D(f ρ ‖ f σ) ≤ D(ρ ‖ σ)`, if `ρ` is supported on `σ`. -/
theorem relativeEntropy_apply_le {f : DensityOperator H → DensityOperator K}
    (hf : IsPhysicalOperation f) {ρ σ : DensityOperator H} (h : SupportedOn ρ σ) :
    relativeEntropy (f ρ) (f σ) ≤ relativeEntropy ρ σ := by
  obtain ⟨n, W, hW, hf⟩ := exists_isometry_of_isPhysicalOperation hf
  rw [hf, hf, ← relativeEntropy_isometryTransform W hW ρ σ]
  exact relativeEntropy_reducedFst_le (supportedOn_isometryTransform W hW h)

/-- The data processing inequality for a channel. -/
theorem relativeEntropy_channel_apply_le {Φ : SuperOp H K} (hΦ : IsChannel Φ)
    {ρ σ : DensityOperator H} (h : SupportedOn ρ σ) :
    relativeEntropy (hΦ.apply ρ) (hΦ.apply σ) ≤ relativeEntropy ρ σ :=
  relativeEntropy_apply_le hΦ.isPhysicalOperation h

/-- **Reversible operations keep the relative entropy**: if a physical operation `g` recovers both
states from `f ρ` and `f σ`, then `D(f ρ ‖ f σ) = D(ρ ‖ σ)`. -/
theorem relativeEntropy_apply_eq_of_recovery {f : DensityOperator H → DensityOperator K}
    {g : DensityOperator K → DensityOperator H} (hf : IsPhysicalOperation f)
    (hg : IsPhysicalOperation g) {ρ σ : DensityOperator H} (h : SupportedOn ρ σ)
    (hρ : g (f ρ) = ρ) (hσ : g (f σ) = σ) :
    relativeEntropy (f ρ) (f σ) = relativeEntropy ρ σ := by
  refine le_antisymm (relativeEntropy_apply_le hf h) ?_
  have h' := relativeEntropy_apply_le hg (supportedOn_apply hf h)
  rwa [hρ, hσ] at h'

end PhysicsMath.QuantumMechanics.Information
