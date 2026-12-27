module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import PhysicsMath.QuantumMechanics.Unbounded.Bounded
public import PhysicsMath.QuantumMechanics.Unbounded.Diagonal

/-!
# Measurement of a diagonal observable

The projections `|bᵢ⟩⟨bᵢ|` on the vectors of a Hilbert basis form a measurement with countably
many outcomes, so the Born rule of `Unbounded/Postulates.lean` applies to it. With the outcome `i`
read as the value `Eᵢ`, it measures the diagonal observable: the mean outcome is the expectation
value and the mean square outcome is `‖H ψ‖²`. If some `Eᵢ` coincide, the outcome `i` says more
than the value of the observable.

## Main definitions
- `basisMeasurement b`

## Main results
- `born_basis`: the probability of the outcome `i` is `|⟨bᵢ, ψ⟩|²`
- `hasSum_mean_energy`, `hasSum_mean_sq_energy`

## References
- J. J. Sakurai, *Modern Quantum Mechanics*, §1.4
-/

@[expose] public section

open scoped InnerProductSpace

namespace PhysicsMath.QuantumMechanics.Unbounded

open Foundations InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} (b : HilbertBasis ι ℂ H) (E : ι → ℝ)

/-- The measurement that asks in which of the basis states `bᵢ` the system is. -/
noncomputable def basisMeasurement : DiscreteMeasurement H ι where
  proj i := rankOne ℂ (b i) (b i)
  isStarProjection i := isStarProjection_rankOne_self (b.orthonormal.norm_eq_one i)
  hasSum_proj v := by
    have h := b.hasSum_repr v
    simpa only [rankOne_apply, b.repr_apply_apply] using h

/-- The probability of the outcome `i` is `|⟨bᵢ, ψ⟩|²`. -/
theorem born_basis {ψ : State H} {p : ι → ℝ}
    (h : IsDiscreteBornDistribution (basisMeasurement b) ψ p) (i : ι) :
    p i = ‖⟪b i, ψ.vec⟫_ℂ‖ ^ 2 := by
  rw [h.born i]
  change ‖rankOne ℂ (b i) (b i) ψ.vec‖ ^ 2 = _
  rw [rankOne_apply, norm_smul, b.orthonormal.norm_eq_one, mul_one]

/-- The mean outcome of the measurement is the expectation value of the diagonal observable. -/
theorem hasSum_mean_energy {ψ : State H} {p : ι → ℝ}
    (h : IsDiscreteBornDistribution (basisMeasurement b) ψ p)
    (hψ : ψ.vec ∈ (diagonal b E).1.domain) :
    HasSum (fun i => E i * p i) (expectation (diagonal b E).1 ⟨ψ.vec, hψ⟩) := by
  simp only [born_basis b h]
  exact hasSum_expectation_diagonal b E ⟨ψ.vec, hψ⟩

/-- The mean square outcome is `‖H ψ‖²`, so the variance of the outcomes is the variance of the
diagonal observable (`variance_eq`). -/
theorem hasSum_mean_sq_energy {ψ : State H} {p : ι → ℝ}
    (h : IsDiscreteBornDistribution (basisMeasurement b) ψ p)
    (hψ : ψ.vec ∈ (diagonal b E).1.domain) :
    HasSum (fun i => E i ^ 2 * p i) (‖(diagonal b E).1 ⟨ψ.vec, hψ⟩‖ ^ 2) := by
  have h' := b.hasSum_norm_inner_sq ((diagonal b E).1 ⟨ψ.vec, hψ⟩)
  have hi : ∀ i, ‖⟪b i, (diagonal b E).1 ⟨ψ.vec, hψ⟩⟫_ℂ‖ ^ 2 = E i ^ 2 * p i := by
    intro i
    rw [born_basis b h, ← b.repr_apply_apply, ← b.repr_apply_apply,
      show b.repr ((diagonal b E).1 ⟨ψ.vec, hψ⟩) i = E i * b.repr ψ.vec i from
        repr_diagonalPMap b E ⟨ψ.vec, hψ⟩ i,
      norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simpa only [hi] using h'

end PhysicsMath.QuantumMechanics.Unbounded
