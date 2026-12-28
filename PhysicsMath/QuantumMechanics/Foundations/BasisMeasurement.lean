module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import PhysicsMath.QuantumMechanics.Foundations.Measurement

/-!
# The measurement in an orthonormal basis

The projective measurement whose outcomes are the vectors of an orthonormal basis `b`: the
projections are `|bᵢ⟩⟨bᵢ|`. Only the definition and an algebraic property; the probabilities of the
outcomes are given by the Born rule in `Postulates.lean`.

## Main definitions
- `ProjectiveMeasurement.ofBasis b`

## Main results
- `ProjectiveMeasurement.norm_sq_ofBasis_proj`: `‖Pᵢ v‖² = |⟪bᵢ, v⟫|²`

## References
- J. von Neumann, *Mathematical Foundations of Quantum Mechanics*, Ch. III
-/

@[expose] public section

open scoped InnerProductSpace
open InnerProductSpace

namespace PhysicsMath.QuantumMechanics.Foundations.ProjectiveMeasurement

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι]

/-- The projective measurement in the orthonormal basis `b`. -/
noncomputable def ofBasis (b : OrthonormalBasis ι ℂ H) : ProjectiveMeasurement H ι where
  proj i := rankOne ℂ (b i) (b i)
  isStarProjection i := isStarProjection_rankOne_self (b.norm_eq_one i)
  sum_proj := by
    ext1 v
    rw [_root_.sum_apply]
    simp only [rankOne_apply, one_apply_eq_self]
    exact b.sum_repr' v

/-- The projection onto `bᵢ` leaves the component `⟪bᵢ, v⟫`. -/
theorem norm_sq_ofBasis_proj (b : OrthonormalBasis ι ℂ H) (i : ι) (v : H) :
    ‖(ofBasis b).proj i v‖ ^ 2 = ‖⟪b i, v⟫_ℂ‖ ^ 2 := by
  rw [ofBasis, rankOne_apply, norm_smul, b.norm_eq_one, mul_one]

end PhysicsMath.QuantumMechanics.Foundations.ProjectiveMeasurement
