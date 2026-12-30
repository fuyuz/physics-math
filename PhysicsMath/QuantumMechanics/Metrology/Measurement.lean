module

public import PhysicsMath.QuantumMechanics.Channels.Dilation
public import PhysicsMath.QuantumMechanics.Information.HolevoBound

/-!
# Generalized measurements

A generalized measurement is a family of positive operators `E y` with `∑ E y = 1`, the
`EffectMeasurement` of `QuantumMechanics/Information`; the outcome `y` has the probability
`tr (ρ E y)`. A projective measurement of the system together with an ancilla in a fixed state
gives such a family: this is the easy direction of Naimark's theorem, and it shows that these
measurements are physical. Applying a channel before a measurement is again a measurement.

## Physical assumptions
Probabilities `tr (ρ E y)` for effects that are not projections are an input. They follow from the
Born rule for measurements realized with an ancilla, `exists_effectMeasurement_of_ancilla`; that
every family of effects can be realized in this way is not proved.

## Main results
- `exists_effectMeasurement_of_ancilla`: system and ancilla give effects
- `exists_effectMeasurement_pullback`: a channel followed by a measurement is a measurement

## Not covered
Naimark's theorem (every generalized measurement is a projective one on a larger system), the state
after the measurement, continuous outcomes.

## References
- C. W. Helstrom, *Quantum detection and estimation theory*, J. Stat. Phys. 1, 231 (1969)
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct ComplexOrder

namespace PhysicsMath.QuantumMechanics.Metrology

open Foundations Composite MixedStates MixedStates.DensityOperator Channels Information
  InnerProductSpace

variable {H K E : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] [CompleteSpace K]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {μ : Type*} [Fintype μ]

/-- **A projective measurement of the system and an ancilla in the state `e`** is a generalized
measurement of the system: its effects are `V† P y V` with `V v = v ⊗ e`. -/
theorem exists_effectMeasurement_of_ancilla (P : ProjectiveMeasurement (H ⊗[ℂ] E) μ)
    (e : State E) :
    ∃ M : EffectMeasurement H μ, ∀ (ρ : DensityOperator H) (y : μ),
      M.prob ρ y = (ρ.tmul (ofState e)).expectation (P.proj y) := by
  set V : H →L[ℂ] H ⊗[ℂ] E := tmulRight e.vec with hV
  have hP : ∀ y, (P.proj y).IsPositive := fun y =>
    ContinuousLinearMap.IsPositive.of_isStarProjection (P.isStarProjection y)
  have hVV : V.adjoint ∘L V = 1 := by
    rw [hV, adjoint_tmulRight_comp_tmulRight, inner_self_eq_norm_sq_to_K, e.norm_vec]
    simp
  refine ⟨⟨fun y => V.adjoint ∘L P.proj y ∘L V, fun y => (hP y).adjoint_conj V, ?_⟩,
    fun ρ y => ?_⟩
  · rw [← ContinuousLinearMap.comp_finsetSum, ← ContinuousLinearMap.finsetSum_comp,
      P.sum_proj]
    exact hVV
  · have h : (ρ.tmul (ofState e)).op = V ∘L ρ.op ∘L V.adjoint := by
      rw [hV, tmulRight_comp_adjoint]
      rfl
    have h2 := tr_adjoint_conj_mul V.adjoint ρ.op (P.proj y)
    rw [ContinuousLinearMap.adjoint_adjoint] at h2
    rw [EffectMeasurement.prob, DensityOperator.expectation, h, h2]

/-- **A channel followed by a measurement is a measurement**, with the effects
`∑ k, V k† E y V k` of the Kraus operators. The equality of the traces holds for all operators, so
also for the derivatives of density operators. -/
theorem exists_effectMeasurement_pullback {Φ : SuperOp H K} (hΦ : IsChannel Φ)
    (M : EffectMeasurement K μ) :
    ∃ M' : EffectMeasurement H μ,
      ∀ (X : Op H) (y : μ), tr (X * M'.effect y) = tr (Φ X * M.effect y) := by
  obtain ⟨n, V, hV, rfl⟩ := (isChannel_iff_kraus Φ).mp hΦ
  refine ⟨⟨fun y => ∑ k, (V k).adjoint ∘L M.effect y ∘L V k,
    fun y => ContinuousLinearMap.isPositive_sum _ fun k _ => (M.isPositive y).adjoint_conj _,
    ?_⟩, fun X y => ?_⟩
  · rw [Finset.sum_comm]
    simp only [← ContinuousLinearMap.comp_finsetSum, ← ContinuousLinearMap.finsetSum_comp,
      M.sum_effect]
    exact hV
  · rw [krausMap_apply, Finset.sum_mul, Finset.mul_sum, tr_sum, tr_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := tr_adjoint_conj_mul (V k).adjoint X (M.effect y)
    rw [ContinuousLinearMap.adjoint_adjoint] at h
    exact h.symm

end PhysicsMath.QuantumMechanics.Metrology
