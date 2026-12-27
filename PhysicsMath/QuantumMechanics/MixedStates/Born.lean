module

public import PhysicsMath.QuantumMechanics.Foundations.BornRule
public import PhysicsMath.QuantumMechanics.MixedStates.Basic

/-!
# The Born rule for ensembles

If the pure state `ψ k` is prepared with probability `w k`, the law of total probability gives the
outcome `i` the probability `∑ k, w k * q k i`, where `q k` is the Born distribution of `ψ k`. This
equals `Tr (ρ P i)` for the density operator `ρ = ∑ k, w k |ψ k⟩⟨ψ k|`. Hence the Born rule for
mixed states is a consequence of the one for pure states, and ensembles with the same density
operator cannot be distinguished by any projective measurement.

## Main results
- `DensityOperator.expectation_ofState_proj`: `Tr (|ψ⟩⟨ψ| P i) = ‖P i ψ‖²`
- `DensityOperator.sum_mul_born_eq_expectation_mix`: the Born rule for ensembles

## References
- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, §2.4.1
-/

@[expose] public section

namespace PhysicsMath.QuantumMechanics.MixedStates.DensityOperator

open Foundations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `Tr (|ψ⟩⟨ψ| P i) = ‖P i ψ‖²`, the Born probability of the pure state. -/
theorem expectation_ofState_proj (M : ProjectiveMeasurement H ι) (ψ : State H) (i : ι) :
    (ofState ψ).expectation (M.proj i) = ‖M.proj i ψ.vec‖ ^ 2 := by
  rw [expectation_ofState, M.norm_sq_proj]

/-- **Born rule for ensembles**: the total probability of the outcome `i` is `Tr (ρ P i)`. -/
theorem sum_mul_born_eq_expectation_mix (M : ProjectiveMeasurement H ι) (w : κ → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1) (ψ : κ → State H) {q : κ → ι → ℝ}
    (hq : ∀ k, IsBornDistribution M (ψ k) (q k)) (i : ι) :
    ∑ k, w k * q k i = (mix w hw hsum fun k => ofState (ψ k)).expectation (M.proj i) := by
  rw [expectation_mix]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(hq k).born, expectation_ofState_proj]

end PhysicsMath.QuantumMechanics.MixedStates.DensityOperator
