module

public import PhysicsMath.QuantumMechanics.Entropy.Isometry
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
environment, followed by ignoring the environment. An isometry does not change the relative entropy
(`Entropy/Isometry`), and ignoring a part cannot increase it (`Entropy/Monotonicity`).

Entropies are measured with the natural logarithm, in units of `k_B` (nats).

## Restriction: finite dimensions
All Hilbert spaces are finite-dimensional. Operations are deterministic (trace-preserving).

## Main results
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
