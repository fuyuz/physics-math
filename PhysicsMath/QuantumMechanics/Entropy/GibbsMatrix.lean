module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import PhysicsMath.Mathematics.MatrixExp
public import PhysicsMath.QuantumMechanics.Entropy.Gibbs

/-!
# The Gibbs state of a Hamiltonian matrix

`Gibbs` defines the Gibbs state `exp (-βH)/Z` of an observable and proves that it has the smallest
free energy. Here this is applied to a Hermitian matrix, with the formulas for a matrix that is
diagonalized by a unitary matrix.

## Physical assumptions
None. That thermal equilibrium at the temperature `1/β` is described by the Gibbs state is the
input of the files that use this one (`k_B = 1`).

## Main definitions
- `matrixObservable`: the observable of a Hermitian matrix
- `thermalState`, `thermalFreeEnergy`, `thermalExpectation`

## Main results
- `thermalFreeEnergy_le_of_posSemidef`: a larger Hamiltonian has the larger free energy
- `thermalFreeEnergy_conj_diagonal`, `thermalExpectation_conj_diagonal`: for `H = U D U*`

## References
- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, ch. 11
-/

@[expose] public section

open Matrix Real
open scoped ComplexOrder InnerProductSpace

namespace PhysicsMath.QuantumMechanics.Entropy

open MixedStates MixedStates.DensityOperator StatisticalMechanics.Canonical Mathematics

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M M' U X : Matrix ι ι ℂ} {d : ι → ℝ} {β : ℝ}

/-- The observable of a Hermitian matrix. -/
noncomputable def matrixObservable (M : Matrix ι ι ℂ) (hM : M.IsHermitian) :
    Foundations.Observable (EuclideanSpace ℂ ι) :=
  ⟨toEuclideanCLM (𝕜 := ℂ) M, by
    rw [selfAdjoint.mem_iff, ← map_star, star_eq_conjTranspose, hM.eq]⟩

/-- The trace of a matrix is the trace of its operator. -/
theorem tr_toEuclideanCLM (M : Matrix ι ι ℂ) : tr (toEuclideanCLM (𝕜 := ℂ) M) = M.trace := by
  rw [tr, coe_toEuclideanCLM_eq_toEuclideanLin, toEuclideanLin_eq_toLin_orthonormal,
    trace_toLin_eq]

variable [Nonempty ι]

/-- The **Gibbs state** of the Hamiltonian matrix `M`. -/
noncomputable def thermalState (M : Matrix ι ι ℂ) (hM : M.IsHermitian) (β : ℝ) :
    DensityOperator (EuclideanSpace ℂ ι) :=
  gibbsState (matrixObservable M hM) β

/-- The **free energy** `⟨H⟩ - S/β` of the Gibbs state: the free energy of the system with the
Hamiltonian `M` at the temperature `1/β`. -/
noncomputable def thermalFreeEnergy (M : Matrix ι ι ℂ) (hM : M.IsHermitian) (β : ℝ) : ℝ :=
  freeEnergy (matrixObservable M hM) β (thermalState M hM β)

/-- The expectation value `Tr (ρ X)` in the Gibbs state of `M`. -/
noncomputable def thermalExpectation (M : Matrix ι ι ℂ) (hM : M.IsHermitian) (β : ℝ)
    (X : Matrix ι ι ℂ) : ℂ :=
  tr ((thermalState M hM β).op * toEuclideanCLM (𝕜 := ℂ) X)

open scoped MatrixOrder in
omit [Nonempty ι] in
/-- The expectation value of a positive semidefinite matrix is not negative. -/
theorem expectation_nonneg_of_posSemidef (ρ : DensityOperator (EuclideanSpace ℂ ι))
    (hX : X.PosSemidef) : 0 ≤ ρ.expectation (toEuclideanCLM (𝕜 := ℂ) X) := by
  refine ρ.expectation_nonneg (map_nonneg (toEuclideanCLM (𝕜 := ℂ) (n := ι)) ?_)
  exact nonneg_iff_posSemidef.2 hX

/-- **A larger Hamiltonian has the larger free energy**: if `M' - M` is positive semidefinite, the
free energy of `M` is at most that of `M'`. This is the variational principle for the free energy,
with the Gibbs state of `M'` as the trial state. -/
theorem thermalFreeEnergy_le_of_posSemidef (hM : M.IsHermitian) (hM' : M'.IsHermitian)
    (h : (M' - M).PosSemidef) (hβ : 0 < β) :
    thermalFreeEnergy M hM β ≤ thermalFreeEnergy M' hM' β := by
  refine (freeEnergy_gibbsState_le (matrixObservable M hM) β hβ (thermalState M' hM' β)).trans ?_
  have hpos := expectation_nonneg_of_posSemidef (thermalState M' hM' β) h
  rw [map_sub, DensityOperator.expectation_sub] at hpos
  rw [thermalFreeEnergy, freeEnergy, freeEnergy]
  simp only [matrixObservable]
  linarith

/-! ### A diagonalized Hamiltonian -/

variable (hU : U ∈ unitaryGroup ι ℂ) (hM : M.IsHermitian)
  (hMd : M = U * Matrix.diagonal (fun i => (d i : ℂ)) * star U)
include hU hMd

omit [Nonempty ι] hU hMd in
/-- The exponential of the operator of a matrix is the operator of its exponential. -/
private theorem exp_neg_smul_matrixObservable (β : ℝ) :
    NormedSpace.exp ((-β : ℂ) • (matrixObservable M hM : EuclideanSpace ℂ ι →L[ℂ] _))
      = toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp ((-β : ℂ) • M)) := by
  simp only [matrixObservable]
  rw [← map_smul, exp_toEuclideanCLM]

/-- The partition function of `U D U*` is `∑ exp (-β d i)`. -/
theorem partitionFunction_conj_diagonal (β : ℝ) :
    partitionFunction (energies (matrixObservable M hM)) β = ∑ i, Real.exp (-β * d i) := by
  have h := (thermalState M hM β).tr_op
  have htr : (NormedSpace.exp ((-β : ℂ) • M)).trace
      = ((∑ i, Real.exp (-β * d i) : ℝ) : ℂ) := by
    rw [hMd, exp_conj_diagonal hU, trace_mul_comm, ← mul_assoc,
      Unitary.star_mul_self_of_mem hU, one_mul, trace_diagonal, Complex.ofReal_sum]
  rw [thermalState, gibbsState_op_eq_exp, tr_smul] at h
  have hZ := partitionFunction_pos (energies (matrixObservable M hM)) β
  rw [exp_neg_smul_matrixObservable hM, tr_toEuclideanCLM, htr] at h
  rw [inv_mul_eq_one₀ (Complex.ofReal_ne_zero.2 hZ.ne')] at h
  exact_mod_cast h

/-- The free energy of `U D U*` is `-log (∑ exp (-β d i)) / β`. -/
theorem thermalFreeEnergy_conj_diagonal (hβ : β ≠ 0) :
    thermalFreeEnergy M hM β = -log (∑ i, Real.exp (-β * d i)) / β := by
  rw [thermalFreeEnergy, thermalState, freeEnergy_gibbsState _ _ hβ,
    partitionFunction_conj_diagonal hU hM hMd]

/-- **Expectation values** in the Gibbs state of `U D U*`: the states `U eᵢ` occur with the
probabilities `exp (-β d i) / Z`. -/
theorem thermalExpectation_conj_diagonal (β : ℝ) (X : Matrix ι ι ℂ) :
    thermalExpectation M hM β X
      = (∑ i, (Real.exp (-β * d i) : ℂ) * (star U * X * U) i i)
        / ∑ i, (Real.exp (-β * d i) : ℂ) := by
  have hop : (thermalState M hM β).op
      = ((∑ i, Real.exp (-β * d i) : ℝ) : ℂ)⁻¹
        • toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp ((-β : ℂ) • M)) := by
    rw [thermalState, gibbsState_op_eq_exp, partitionFunction_conj_diagonal hU hM hMd,
      exp_neg_smul_matrixObservable hM]
  have htr : (NormedSpace.exp ((-β : ℂ) • M) * X).trace
      = ∑ i, (Real.exp (-β * d i) : ℂ) * (star U * X * U) i i := by
    rw [hMd, exp_conj_diagonal hU, mul_assoc, mul_assoc, trace_mul_comm, mul_assoc, mul_assoc,
      ← mul_assoc (star U), trace]
    simp only [diag_apply, diagonal_mul]
  rw [thermalExpectation, hop, smul_mul_assoc, tr_smul, ← map_mul, tr_toEuclideanCLM, htr,
    inv_mul_eq_div, Complex.ofReal_sum]

end PhysicsMath.QuantumMechanics.Entropy
