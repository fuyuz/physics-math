module

public import PhysicsMath.QuantumMechanics.Foundations.Examples.SpinHalf
public import PhysicsMath.QuantumMechanics.Information.HolevoBound

/-!
# The data processing inequality can be strict

The completely depolarizing operation on a qubit replaces every state by the maximally mixed state.
It is the measurement channel of the two effects `E y = 1/2`: the outcome is pure chance. It takes
the pure state spin up and the maximally mixed state to the same state, so their relative entropy
drops from a positive value to `0`.

## Main definitions
- `depolarizingMeasurement`, `depolarize`: the operation
- `maximallyMixedQubit`: the state `1/2`

## Main results
- `relativeEntropy_depolarize_lt`: `D(f ρ ‖ f σ) < D(ρ ‖ σ)`

## References
- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, §8.3.4
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder
open Real InnerProductSpace

namespace PhysicsMath.QuantumMechanics.Information

open Foundations Foundations.SpinHalf MixedStates MixedStates.DensityOperator Channels Entropy
  StatisticalMechanics.Canonical

/-- A measurement whose outcome is pure chance: both effects are `1/2`. -/
noncomputable def depolarizingMeasurement : EffectMeasurement Spinor (Fin 2) where
  effect _ := (2⁻¹ : ℂ) • 1
  isPositive _ :=
    ContinuousLinearMap.isPositive_one.smul_of_nonneg
      (by rw [show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num, Complex.zero_le_real]; norm_num)
  sum_effect := by
    rw [Fin.sum_univ_two, ← add_smul]
    norm_num

/-- **The completely depolarizing operation** on a qubit. -/
noncomputable def depolarize : DensityOperator Spinor → DensityOperator Spinor :=
  (isChannel_measurementMap depolarizingMeasurement).apply

/-- It is a physical operation. -/
theorem isPhysicalOperation_depolarize : IsPhysicalOperation depolarize :=
  (isChannel_measurementMap depolarizingMeasurement).isPhysicalOperation

/-- The maximally mixed state `1/2` of a qubit. -/
noncomputable def maximallyMixedQubit : DensityOperator Spinor :=
  depolarize (ofState spinUp)

/-- The operation replaces every state by the maximally mixed state. -/
theorem depolarize_apply (ρ : DensityOperator Spinor) : depolarize ρ = maximallyMixedQubit := by
  have h : ∀ τ : DensityOperator Spinor, depolarizingMeasurement.prob τ = fun _ => 2⁻¹ :=
    fun τ => funext fun y => by
      simp only [EffectMeasurement.prob, depolarizingMeasurement, mul_smul_comm, mul_one, tr_smul,
        τ.tr_op]
      norm_num
  simp only [maximallyMixedQubit, depolarize, apply_measurementMap, h]

/-- The entropy of the maximally mixed qubit is `log 2`: one bit. -/
theorem vonNeumannEntropy_maximallyMixedQubit :
    vonNeumannEntropy maximallyMixedQubit = log 2 := by
  have h : depolarizingMeasurement.prob (ofState spinUp) = fun _ => 2⁻¹ := funext fun y => by
    simp only [EffectMeasurement.prob, depolarizingMeasurement, mul_smul_comm, mul_one, tr_smul,
      DensityOperator.tr_op]
    norm_num
  rw [maximallyMixedQubit, depolarize, apply_measurementMap, vonNeumannEntropy_diagonal, h, entropy,
    Fin.sum_univ_two, negMulLog, log_inv]
  ring

/-- Every state is supported on the maximally mixed state, which is positive definite. -/
theorem supportedOn_maximallyMixedQubit (ρ : DensityOperator Spinor) :
    SupportedOn ρ maximallyMixedQubit := by
  refine supportedOn_of_posDef (fun v hv => ?_) ρ
  have h : maximallyMixedQubit.op v = (2⁻¹ : ℂ) • v := by
    have hp : depolarizingMeasurement.prob (ofState spinUp) = fun _ => 2⁻¹ := funext fun y => by
      simp only [EffectMeasurement.prob, depolarizingMeasurement, mul_smul_comm, mul_one, tr_smul,
        DensityOperator.tr_op]
      norm_num
    have hop : maximallyMixedQubit.op = (2⁻¹ : ℂ) • 1 := by
      refine op_eq_of_apply (EuclideanSpace.basisFun (Fin 2) ℂ) fun i => ?_
      rw [maximallyMixedQubit, depolarize, apply_measurementMap, diagonal_apply, hp,
        _root_.smul_apply, one_apply_eq_self]
      norm_num
    rw [hop, _root_.smul_apply, one_apply_eq_self]
  rw [h, inner_smul_right, inner_self_eq_norm_sq_to_K]
  have h2 : (2⁻¹ : ℂ) * (‖v‖ : ℂ) ^ 2 = ((2⁻¹ * ‖v‖ ^ 2 : ℝ) : ℂ) := by norm_num
  change 0 < ((2⁻¹ : ℂ) * (‖v‖ : ℂ) ^ 2).re
  rw [h2, Complex.ofReal_re]
  have := norm_pos_iff.mpr hv
  positivity

/-- **The data processing inequality can be strict**: the depolarizing operation makes spin up and
the maximally mixed state indistinguishable, `D(f ρ ‖ f σ) = 0 < D(ρ ‖ σ)`. -/
theorem relativeEntropy_depolarize_lt :
    relativeEntropy (depolarize (ofState spinUp)) (depolarize maximallyMixedQubit)
      < relativeEntropy (ofState spinUp) maximallyMixedQubit := by
  have hsupp := supportedOn_maximallyMixedQubit (ofState spinUp)
  rw [depolarize_apply, depolarize_apply, relativeEntropy_self]
  refine (relativeEntropy_nonneg hsupp).lt_of_ne fun h => ?_
  have heq := (relativeEntropy_eq_zero_iff hsupp).mp h.symm
  have hS := congrArg vonNeumannEntropy heq
  rw [vonNeumannEntropy_ofState, vonNeumannEntropy_maximallyMixedQubit] at hS
  exact (log_pos one_lt_two).ne hS

end PhysicsMath.QuantumMechanics.Information
