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

/-- **An isometry does not change the relative entropy**: `D(W ρ W† ‖ W σ W†) = D(ρ ‖ σ)` if `ρ` is
supported on `σ`. -/
theorem relativeEntropy_isometryTransform (W : H →L[ℂ] K) (hW : W.adjoint ∘L W = 1)
    {ρ σ : DensityOperator H} (h : SupportedOn ρ σ) :
    relativeEntropy (isometryTransform W hW ρ) (isometryTransform W hW σ)
      = relativeEntropy ρ σ := by
  set b := stdOrthonormalBasis ℂ H
  set a : State H := ⟨b ⟨0, finrank_pos_of_densityOperator ρ⟩, b.norm_eq_one _⟩ with ha
  have hnorm : ∀ x, ‖W x‖ = ‖x‖ := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self W).mpr hW
  set e : State K := ⟨W a.vec, by rw [hnorm, a.norm_vec]⟩ with he
  set V : H →L[ℂ] H ⊗[ℂ] K := tmulLeft a.vec ∘L W with hV
  have hViso : V.adjoint ∘L V = 1 := by
    refine (ContinuousLinearMap.norm_map_iff_adjoint_comp_self V).mp fun x => ?_
    change ‖a.vec ⊗ₜ[ℂ] W x‖ = ‖x‖
    rw [TensorProduct.norm_tmul, a.norm_vec, one_mul, hnorm]
  obtain ⟨U, hU⟩ := exists_unitary_of_isometry V hViso e
  -- `U (τ ⊗ |e⟩⟨e|) U† = |a⟩⟨a| ⊗ W τ W†`
  have key : ∀ τ : DensityOperator H,
      unitaryTransform (Unitary.linearIsometryEquiv U) (tprod τ (ofState e))
        = tprod (ofState a) (isometryTransform W hW τ) := fun τ => by
    rw [← conjUnitary_eq_unitaryTransform]
    refine DensityOperator.ext ?_
    have h1 : (tprod τ (ofState e)).op = tmulRight e.vec ∘L τ.op ∘L (tmulRight e.vec).adjoint := by
      rw [tprod_op, tmulRight_comp_adjoint]
      rfl
    have h2 : (tprod (ofState a) (isometryTransform W hW τ)).op = V ∘L τ.op ∘L V.adjoint := by
      have h3 : ∀ B : K →L[ℂ] K, tmulLeft a.vec ∘L B ∘L (tmulLeft (H₂ := K) a.vec).adjoint
          = TensorProduct.mapL (rankOne ℂ a.vec a.vec) B := fun B => by
        refine ContinuousLinearMap.coe_inj.mp (TensorProduct.ext' fun x y => ?_)
        change tmulLeft a.vec (B ((tmulLeft (H₂ := K) a.vec).adjoint (x ⊗ₜ y)))
          = TensorProduct.mapL (rankOne ℂ a.vec a.vec) B (x ⊗ₜ y)
        rw [adjoint_tmulLeft_tmul, map_smul, map_smul, TensorProduct.mapL_tmul, rankOne_apply,
          ← TensorProduct.smul_tmul']
        rfl
      rw [tprod_op, hV, ContinuousLinearMap.adjoint_comp]
      exact (h3 (W ∘L τ.op ∘L W.adjoint)).symm
    change (U : Op (H ⊗[ℂ] K)) * (tprod τ (ofState e)).op * star (U : Op (H ⊗[ℂ] K)) = _
    rw [h1, h2, ← hU, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.star_eq_adjoint]
    rfl
  have h1 := relativeEntropy_unitaryTransform (Unitary.linearIsometryEquiv U)
    (tprod ρ (ofState e)) (tprod σ (ofState e))
  have hee : SupportedOn (ofState e) (ofState e) := fun _ hv => hv
  have haa : SupportedOn (ofState a) (ofState a) := fun _ hv => hv
  rw [key, key, relativeEntropy_tprod haa (supportedOn_isometryTransform W hW h),
    relativeEntropy_tprod h hee, relativeEntropy_self, relativeEntropy_self, zero_add,
    add_zero] at h1
  exact h1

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
  rw [hf, hf, ← relativeEntropy_isometryTransform W hW h]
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
