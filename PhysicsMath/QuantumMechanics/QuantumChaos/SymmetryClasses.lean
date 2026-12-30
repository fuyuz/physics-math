module

public import PhysicsMath.Mathematics.RealStructure
public import PhysicsMath.QuantumMechanics.Foundations.Basic

/-!
# Time reversal and the two classes of matrices (Dyson)

A time reversal is an antiunitary operator `Θ`. For `Θ² = 1` (no spin, or an even number of
half-integer spins) there is an orthonormal basis of states that are invariant under it. In every
such basis a Hamiltonian with this symmetry is a **real symmetric** matrix, and a scattering
matrix with this symmetry, `Θ S Θ⁻¹ = S⁻¹`, is **symmetric**, `Sᵀ = S`. Without the symmetry a
Hamiltonian is only Hermitian and `S` only unitary. These are the sets of matrices on which the
random matrix ensembles are defined (`GaussianEnsembles`, `ChaoticCavity`). The case `Θ² = -1`
is Kramers' (`TimeReversal/`).

## Physical assumptions
The time reversal symmetry of the system, with `Θ² = 1`: an input that describes the system. No
statistical assumption is used in this file.

## Main results
- `hamiltonian_realSymmetric`: an invariant Hamiltonian is real symmetric
- `scattering_symmetric_iff`: `Θ S Θ⁻¹ = S†` means `Sᵀ = S`
- `exists_real_basis`: the basis exists

## Not covered
`Θ² = -1` with its quaternion matrices (the symplectic ensemble); the other seven classes of
Altland and Zirnbauer.

## References
- F. J. Dyson, *The Threefold Way. Algebraic Structure of Symmetry Groups and Ensembles in
  Quantum Mechanics*, J. Math. Phys. **3**, 1199 (1962)
-/

@[expose] public section

open Module PhysicsMath.Mathematics PhysicsMath.QuantumMechanics.Foundations
open scoped InnerProductSpace

namespace PhysicsMath.QuantumMechanics.QuantumChaos

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H] {Θ : H ≃ₗᵢ⋆[ℂ] H} {ι : Type*} [Fintype ι] {b : OrthonormalBasis ι ℂ H}

omit [CompleteSpace H] in
/-- A time reversal with `Θ² = 1` has an orthonormal basis of invariant states. -/
theorem exists_real_basis (h2 : ∀ x, Θ (Θ x) = x) :
    ∃ b : OrthonormalBasis (Fin (finrank ℂ H)) ℂ H, ∀ i, Θ (b i) = b i :=
  exists_orthonormalBasis_apply_eq_self Θ h2

omit [FiniteDimensional ℂ H] in
/-- **A Hamiltonian with time reversal symmetry is a real symmetric matrix** in every basis of
invariant states. -/
theorem hamiltonian_realSymmetric (hb : ∀ i, Θ (b i) = b i) (Ham : Observable H)
    (h : ∀ x, Θ ((Ham : H →L[ℂ] H) x) = (Ham : H →L[ℂ] H) (Θ x)) (i j : ι) :
    (⟪b i, (Ham : H →L[ℂ] H) (b j)⟫_ℂ).im = 0
      ∧ ⟪b i, (Ham : H →L[ℂ] H) (b j)⟫_ℂ = ⟪b j, (Ham : H →L[ℂ] H) (b i)⟫_ℂ := by
  have him := (forall_commute_iff_im_inner_apply_eq_zero hb _).1 h i j
  refine ⟨him, ?_⟩
  have hsym : ⟪(Ham : H →L[ℂ] H) (b i), b j⟫_ℂ = ⟪b i, (Ham : H →L[ℂ] H) (b j)⟫_ℂ :=
    Ham.2.isSymmetric (b i) (b j)
  rw [← inner_conj_symm (b j), hsym, Complex.conj_eq_iff_im.2 him]

omit [FiniteDimensional ℂ H] in
/-- **A scattering matrix with time reversal symmetry is symmetric**: `Θ S Θ⁻¹ = S†` (for a
unitary `S` the right side is `S⁻¹`) means `Sᵀ = S` in a basis of invariant states. -/
theorem scattering_symmetric_iff (hb : ∀ i, Θ (b i) = b i) (S : H →L[ℂ] H) :
    antiConj Θ S = S.adjoint ↔ ∀ i j, ⟪b i, S (b j)⟫_ℂ = ⟪b j, S (b i)⟫_ℂ :=
  antiConj_eq_adjoint_iff hb S

end PhysicsMath.QuantumMechanics.QuantumChaos
