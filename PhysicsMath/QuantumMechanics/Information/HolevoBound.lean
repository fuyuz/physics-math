module

public import PhysicsMath.QuantumMechanics.Information.ClassicalMutualInformation
public import PhysicsMath.QuantumMechanics.Information.Holevo

/-!
# Holevo's bound

A sender prepares the state `ρ x` with probability `p x`; a receiver measures the system and gets
the outcome `y`. The mutual information between `x` and `y` is at most Holevo's quantity `χ` of the
ensemble, whatever the measurement is. Hence a `d`-dimensional quantum system carries at most
`log d` of classical information; `n` qubits carry at most `n log 2`, that is `n` bits.

A general measurement is described by **effects** `E y ≥ 0` with `∑ E y = 1`, and the probability of
the outcome `y` in the state `ρ` is taken to be `Tr (ρ E y)`. For projections this is the Born rule
(`MixedStates/Born`). For other effects it is the definition used here; that every such measurement
can be realised by a projective measurement on a larger system (Naimark) is not proved. The bound
for projective measurements does not depend on this. The converse, that a projective measurement
with an ancilla gives effects, is in `QuantumMechanics/Metrology/Measurement.lean`; the bounds on
the estimation of a parameter from such measurements are in `QuantumMechanics/Metrology/`.

The proof applies the measurement as a channel `ρ ↦ ∑ y, Tr (ρ E y) |y⟩⟨y|`, which does not increase
`χ` (`Holevo`), and computes `χ` of the resulting diagonal states.

Information is measured with the natural logarithm (nats); one bit is `log 2`. No postulate is
added.

## Restriction: finite dimensions
The Hilbert space, the set of letters and the set of outcomes are finite. One system is measured at
a time; this says nothing about channel capacity with many uses.

## Main definitions
- `EffectMeasurement H μ`: a measurement given by its effects
- `EffectMeasurement.prob M ρ`: `Tr (ρ E y)`
- `measurementMap M`: the channel that writes the outcome into a register
- `jointDistribution p M ρ`: `p x · Tr (ρ x E y)`
- `ProjectiveMeasurement.toEffects`: a projective measurement as a special case

## Main results
- `isChannel_measurementMap`
- `holevo_bound`, `holevo_bound_projective`: **Holevo's bound** `I(X:Y) ≤ χ`
- `classicalMutualInformation_le_log_finrank`: `I(X:Y) ≤ log d`
- `classicalMutualInformation_le_of_qubits`: `n` qubits carry at most `n log 2`

## References
- A. S. Holevo, *Bounds for the quantity of information transmitted by a quantum communication
  channel*, Probl. Peredachi Inf. **9**, 3 (1973)
- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, §2.2.6, §12.1
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct ComplexOrder
open Real InnerProductSpace

namespace PhysicsMath.QuantumMechanics.Information

open Foundations Composite MixedStates MixedStates.DensityOperator Channels Entropy
  StatisticalMechanics.Canonical StatisticalMechanics.FluctuationTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable {κ μ : Type*} [Fintype κ] [Fintype μ]

/-! ### General measurements -/

/-- A measurement with the outcomes `μ`, described by its **effects**: positive operators `E y` that
add up to the identity. The effects need not be projections. -/
structure EffectMeasurement (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (μ : Type*) [Fintype μ] where
  /-- The effect `E y` of the outcome `y`; `Tr (ρ E y)` is its probability. -/
  effect : μ → H →L[ℂ] H
  /-- Probabilities are not negative: `E y ≥ 0`. -/
  isPositive : ∀ y, (effect y).IsPositive
  /-- Some outcome occurs: `∑ E y = 1`. -/
  sum_effect : ∑ y, effect y = 1

/-- The probability `Tr (ρ E y)` of the outcome `y` in the state `ρ`. -/
noncomputable def EffectMeasurement.prob (M : EffectMeasurement H μ) (ρ : DensityOperator H)
    (y : μ) : ℝ :=
  (tr (ρ.op * M.effect y)).re

/-- A projective measurement is a measurement whose effects are projections. -/
noncomputable def _root_.PhysicsMath.QuantumMechanics.Foundations.ProjectiveMeasurement.toEffects
    (M : ProjectiveMeasurement H μ) : EffectMeasurement H μ where
  effect := M.proj
  isPositive y :=
    ContinuousLinearMap.IsPositive.of_isStarProjection (M.isStarProjection y)
  sum_effect := M.sum_proj

/-- The **measurement channel** `X ↦ ∑ y, Tr (E y X) |y⟩⟨y|`: the system is measured, and only the
outcome is kept, written into a register with the basis states `|y⟩`. -/
noncomputable def measurementMap (M : EffectMeasurement H μ) :
    SuperOp H (EuclideanSpace ℂ μ) where
  toFun X := ∑ y, tr (M.effect y * X)
    • rankOne ℂ (EuclideanSpace.basisFun μ ℂ y) (EuclideanSpace.basisFun μ ℂ y)
  map_add' X Y := by
    simp only [tr, mul_add, ContinuousLinearMap.toLinearMap_add, map_add, add_smul,
      Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [mul_smul_comm, tr_smul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- **The measurement channel is a channel.** Its Kraus operators are `|y⟩⟨uₖ|`, where
`E y = ∑ k, |uₖ⟩⟨uₖ|`. -/
theorem isChannel_measurementMap (M : EffectMeasurement H μ) : IsChannel (measurementMap M) := by
  choose n u hu using fun y =>
    ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp (M.isPositive y)
  set e := EuclideanSpace.basisFun μ ℂ with he
  set V : (Σ y, Fin (n y)) → H →L[ℂ] EuclideanSpace ℂ μ :=
    fun k => rankOne ℂ (e k.1) (u k.1 k.2) with hV
  have h : measurementMap M = krausMap V := by
    refine LinearMap.ext fun X => ?_
    rw [krausMap_apply, Fintype.sum_sigma]
    change ∑ y, tr (M.effect y * X) • rankOne ℂ (e y) (e y) = _
    refine Finset.sum_congr rfl fun y _ => ?_
    have htr : tr (M.effect y * X) = ∑ k, ⟪u y k, X (u y k)⟫_ℂ := by
      rw [tr_mul_comm, hu y, Finset.mul_sum, tr_sum]
      simp only [tr_mul_rankOne]
    rw [htr, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hV, adjoint_rankOne, comp_rankOne]
    rw [rankOne_apply (𝕜 := ℂ) (e y), map_smul, _root_.smul_apply]
  rw [h]
  refine isChannel_krausMap V ?_
  have h1 : ∀ k, (V k).adjoint ∘L V k = rankOne ℂ (u k.1 k.2) (u k.1 k.2) := fun k => by
    simp only [hV, adjoint_rankOne, rankOne_comp_rankOne, e.inner_eq_one, one_smul]
  simp only [h1, Fintype.sum_sigma, ← hu, M.sum_effect]

/-- The probabilities of the outcomes form a probability distribution. -/
theorem EffectMeasurement.isDistribution_prob (M : EffectMeasurement H μ)
    (ρ : DensityOperator H) : IsDistribution (M.prob ρ) := by
  refine ⟨fun y => ?_, ?_⟩
  · obtain ⟨n, u, hu⟩ := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp (M.isPositive y)
    rw [EffectMeasurement.prob, hu, Finset.mul_sum, tr_sum, Complex.re_sum]
    refine Finset.sum_nonneg fun k _ => ?_
    rw [tr_mul_rankOne]
    exact ρ.isPositive.re_inner_nonneg_right _
  · simp only [EffectMeasurement.prob]
    rw [← Complex.re_sum, ← tr_sum, ← Finset.mul_sum, M.sum_effect, mul_one, ρ.tr_op,
      Complex.one_re]

/-- After the measurement channel the register is in the diagonal state with the probabilities of
the outcomes. -/
theorem apply_measurementMap (M : EffectMeasurement H μ) (ρ : DensityOperator H) :
    (isChannel_measurementMap M).apply ρ
      = diagonal (EuclideanSpace.basisFun μ ℂ) (M.prob ρ) (M.isDistribution_prob ρ) := by
  set e := EuclideanSpace.basisFun μ ℂ with he
  refine DensityOperator.ext (op_eq_of_apply e fun z => ?_)
  rw [diagonal_apply]
  change (∑ y, tr (M.effect y * ρ.op) • rankOne ℂ (e y) (e y)) (e z) = _
  have h : tr (M.effect z * ρ.op) = (M.prob ρ z : ℂ) := by
    have h0 : (tr (M.effect z * ρ.op)).im = 0 := by
      obtain ⟨n, u, hu⟩ := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp (M.isPositive z)
      rw [tr_mul_comm, hu, Finset.mul_sum, tr_sum, Complex.im_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [tr_mul_rankOne]
      exact ((Complex.le_def.mp (ρ.isPositive.inner_nonneg_right _)).2).symm
    rw [EffectMeasurement.prob, tr_mul_comm ρ.op]
    exact Complex.ext rfl (by simpa using h0)
  rw [_root_.sum_apply, Finset.sum_eq_single z]
  · rw [_root_.smul_apply, rankOne_apply, e.inner_eq_one, one_smul, h]
  · intro y _ hy
    rw [_root_.smul_apply, rankOne_apply, e.inner_eq_zero hy, zero_smul, smul_zero]
  · exact fun hz => absurd (Finset.mem_univ z) hz

/-! ### The bound -/

/-- The joint distribution `p x · Tr (ρ x E y)` of the letter `x` and the outcome `y`. -/
noncomputable def jointDistribution (p : κ → ℝ) (M : EffectMeasurement H μ)
    (ρ : κ → DensityOperator H) (k : κ × μ) : ℝ :=
  p k.1 * M.prob (ρ k.1) k.2

variable (p : κ → ℝ) (hp : IsDistribution p) (ρ : κ → DensityOperator H)

include hp in
/-- The joint distribution of letter and outcome is a probability distribution. -/
theorem isDistribution_jointDistribution (M : EffectMeasurement H μ) :
    IsDistribution (jointDistribution p M ρ) :=
  ⟨fun k => mul_nonneg (hp.nonneg _) ((M.isDistribution_prob _).nonneg _), by
    simp only [jointDistribution, Fintype.sum_prod_type, ← Finset.mul_sum,
      (M.isDistribution_prob _).sum_eq_one, mul_one, hp.sum_eq_one]⟩

/-- The mutual information of letter and outcome is Holevo's quantity of the states of the
register. -/
theorem classicalMutualInformation_eq_holevoQuantity (M : EffectMeasurement H μ) :
    classicalMutualInformation (jointDistribution p M ρ)
      = holevoQuantity p hp fun x => (isChannel_measurementMap M).apply (ρ x) := by
  set e := EuclideanSpace.basisFun μ ℂ with he
  have hP := isDistribution_jointDistribution p hp ρ M
  have hfst : marginalFst (jointDistribution p M ρ) = p := funext fun x => by
    simp only [marginalFst, jointDistribution, ← Finset.mul_sum,
      (M.isDistribution_prob _).sum_eq_one, mul_one]
  have hsnd := isDistribution_marginalSnd hP
  have havg : averageState p hp (fun x => (isChannel_measurementMap M).apply (ρ x))
      = diagonal e (marginalSnd (jointDistribution p M ρ)) hsnd := by
    refine DensityOperator.ext (op_eq_of_apply e fun y => ?_)
    rw [diagonal_apply]
    simp only [averageState, mix, apply_measurementMap, _root_.sum_apply, _root_.smul_apply,
      ← he, diagonal_apply, smul_smul, ← Complex.ofReal_mul, marginalSnd, jointDistribution,
      Complex.ofReal_sum, Finset.sum_smul]
  have hcond : entropy (jointDistribution p M ρ)
      = entropy p + ∑ x, p x * entropy (M.prob (ρ x)) := by
    simp only [entropy, jointDistribution, Fintype.sum_prod_type, negMulLog_mul,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      (M.isDistribution_prob _).sum_eq_one, one_mul]
  rw [classicalMutualInformation_eq_entropy hP.nonneg, hfst, hcond, holevoQuantity, havg,
    vonNeumannEntropy_diagonal]
  simp only [apply_measurementMap, vonNeumannEntropy_diagonal]
  ring

/-- **Holevo's bound**: whatever measurement is made, the mutual information between the letter `x`
and the outcome `y` is at most `χ`. -/
theorem holevo_bound (M : EffectMeasurement H μ) :
    classicalMutualInformation (jointDistribution p M ρ) ≤ holevoQuantity p hp ρ := by
  rw [classicalMutualInformation_eq_holevoQuantity p hp ρ M]
  exact holevoQuantity_apply_le p hp ρ (isChannel_measurementMap M).isPhysicalOperation

/-- **Holevo's bound for a projective measurement**, with the probabilities of the Born rule. -/
theorem holevo_bound_projective (M : ProjectiveMeasurement H μ) :
    classicalMutualInformation (fun k => p k.1 * (ρ k.1).expectation (M.proj k.2))
      ≤ holevoQuantity p hp ρ :=
  holevo_bound p hp ρ M.toEffects

include hp in
/-- The classical information obtained from the ensemble is at most the entropy of the letters. -/
theorem classicalMutualInformation_le_entropy (M : EffectMeasurement H μ) :
    classicalMutualInformation (jointDistribution p M ρ) ≤ entropy p :=
  (holevo_bound p hp ρ M).trans (holevoQuantity_le_entropy p hp ρ)

include hp in
/-- **A `d`-dimensional system carries at most `log d` of classical information**. -/
theorem classicalMutualInformation_le_log_finrank (M : EffectMeasurement H μ) :
    classicalMutualInformation (jointDistribution p M ρ) ≤ log (Module.finrank ℂ H) :=
  (holevo_bound p hp ρ M).trans (holevoQuantity_le_log_finrank p hp ρ)

include hp in
/-- **`n` qubits carry at most `n` bits** of classical information, `n log 2` in nats. A system of
`n` qubits is described here only by its dimension `2 ^ n`. -/
theorem classicalMutualInformation_le_of_qubits (M : EffectMeasurement H μ) {n : ℕ}
    (hdim : Module.finrank ℂ H = 2 ^ n) :
    classicalMutualInformation (jointDistribution p M ρ) ≤ n * log 2 := by
  have h := classicalMutualInformation_le_log_finrank p hp ρ M
  rwa [hdim, Nat.cast_pow, Nat.cast_ofNat, log_pow] at h

end PhysicsMath.QuantumMechanics.Information
