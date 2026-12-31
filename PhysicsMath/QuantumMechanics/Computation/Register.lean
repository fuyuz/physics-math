module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import PhysicsMath.Mathematics.FiniteUnitaries
public import PhysicsMath.QuantumMechanics.Foundations.BornRule

/-!
# Reading a register

The vocabulary of quantum computation used in this directory: a register is the Hilbert space
`ℂ^α` of a finite set `α` of basis states, a step of a computation is a unitary operator (a linear
isometric equivalence), and at the end the register is measured. Reading the value `g a` of the
basis state `a` is a projective measurement, and the Born rule gives the probabilities of its
outcomes. No assumption beyond the postulates of quantum mechanics is made.

## Main definitions
- `readRegister g`: the measurement of the function `g` of the basis states; `g = id` is the
  measurement in the computational basis

## Main results
- `IsBornDistribution.readRegister_apply`: the probability of the outcome `i` is the sum of
  `|ψ a|²` over the basis states with `g a = i`
- `IsBornDistribution.computational_apply`: in the computational basis it is `|ψ a|²`

## References
- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, §4.5, §4.6
-/

@[expose] public section

namespace PhysicsMath.QuantumMechanics.Computation

open Foundations

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- The measurement of the value `g a` of the basis state `a`: the projection of the outcome `i`
keeps the components with `g a = i`. -/
noncomputable def readRegister (g : α → ι) :
    ProjectiveMeasurement (EuclideanSpace ℂ α) ι where
  proj i := Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ)
    (Matrix.diagonal fun a => if g a = i then 1 else 0)
  isStarProjection i := by
    refine (show IsStarProjection (Matrix.diagonal fun a => if g a = i then (1 : ℂ) else 0)
      from ⟨?_, ?_⟩).map (Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ))
    · rw [IsIdempotentElem, Matrix.diagonal_mul_diagonal]
      congr 1
      funext a
      split <;> simp
    · rw [isSelfAdjoint_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
      congr 1
      funext a
      simp only [Pi.star_apply]
      split <;> simp
  sum_proj := by
    rw [← map_sum, ← map_one (Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ))]
    congr 1
    ext a b
    rw [Matrix.sum_apply]
    by_cases h : a = b
    · subst h
      simp
    · simp [h]

/-- The components of the projected vector. -/
theorem readRegister_proj_apply (g : α → ι) (i : ι) (v : EuclideanSpace ℂ α) (a : α) :
    (readRegister g).proj i v a = if g a = i then v a else 0 := by
  change (Matrix.diagonal fun a => if g a = i then (1 : ℂ) else 0).mulVec v.ofLp a = _
  rw [Matrix.mulVec_diagonal]
  split <;> simp

/-- The squared norm of the projected vector. -/
theorem norm_sq_readRegister_proj (g : α → ι) (i : ι) (v : EuclideanSpace ℂ α) :
    ‖(readRegister g).proj i v‖ ^ 2 = ∑ a, if g a = i then ‖v a‖ ^ 2 else 0 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [readRegister_proj_apply]
  split <;> simp

/-- **Born rule for a register**: the probability of reading `i` is the sum of `|ψ a|²` over the
basis states with `g a = i`. -/
theorem _root_.PhysicsMath.QuantumMechanics.Foundations.IsBornDistribution.readRegister_apply
    {g : α → ι} {ψ : State (EuclideanSpace ℂ α)} {p : ι → ℝ}
    (h : IsBornDistribution (readRegister g) ψ p) (i : ι) :
    p i = ∑ a, if g a = i then ‖ψ.vec a‖ ^ 2 else 0 := by
  rw [h.born, norm_sq_readRegister_proj]

/-- In the computational basis the probability of the outcome `a` is `|ψ a|²`. -/
theorem _root_.PhysicsMath.QuantumMechanics.Foundations.IsBornDistribution.computational_apply
    {ψ : State (EuclideanSpace ℂ α)} {p : α → ℝ} (h : IsBornDistribution (readRegister id) ψ p)
    (a : α) : p a = ‖ψ.vec a‖ ^ 2 := by
  simp [h.readRegister_apply]

end PhysicsMath.QuantumMechanics.Computation
