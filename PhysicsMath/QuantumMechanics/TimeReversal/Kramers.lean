module

public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import PhysicsMath.Mathematics.QuaternionicStructure

/-!
# Time reversal with `Θ² = -1`: Kramers pairs

Time reversal is represented by an antiunitary operator `Θ`. For a system with an odd number of
particles of half-integer spin `Θ² = -1` (see `Spins`). Then every state `ψ` is orthogonal to its
time-reversed state `Θψ`; if the Hamiltonian `H` commutes with `Θ`, both have the same energy, so
every energy level is at least doubly degenerate (Kramers), and no perturbation that respects
time reversal mixes or splits the two states of a pair.

## Physical assumptions
Time reversal is antiunitary with `Θ² = -1`, and the Hamiltonian `H` and the perturbation `V`
commute with it. These describe the system. `H` is a symmetric linear operator on a complex
Hilbert space; no domain questions arise, so bounded operators and matrices are covered, and only
eigenvectors are considered.

## Main results
- `inner_timeReversed`: `⟪ψ, Θψ⟫ = 0`
- `eigen_timeReversed`: `Θψ` has the energy of `ψ`
- `even_finrank_eigenspace`: **Kramers' theorem**: every finite-dimensional eigenspace has even
  dimension
- `exists_kramers_partner`: a state is never the only one of its energy
- `inner_timeReversed_perturbation`: **no backscattering**: `⟪Θψ, Vψ⟫ = 0`
- `inner_perturbation_timeReversed`: `⟪Θψ, VΘψ⟫ = ⟪ψ, Vψ⟫`, no splitting in first order

## Not covered
Continuous spectrum; unbounded Hamiltonians with their domains; the construction of `Θ` from the
representation of the rotation group.

## References
- C. L. Kane, E. J. Mele, *Quantum spin Hall effect in graphene*, Phys. Rev. Lett. **95**, 226801
  (2005)
- C. Wu, B. A. Bernevig, S.-C. Zhang, *Helical liquid and the edge of quantum spin Hall
  systems*, Phys. Rev. Lett. **96**, 106401 (2006)
-/

@[expose] public section

namespace PhysicsMath.QuantumMechanics.TimeReversal

open Module Module.End
open PhysicsMath.Mathematics
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {Θ : H ≃ₗᵢ⋆[ℂ] H}

/-- **A state is orthogonal to its time-reversed state** if `Θ² = -1`. -/
theorem inner_timeReversed (hΘ : ∀ x, Θ (Θ x) = -x) (ψ : H) : ⟪ψ, Θ ψ⟫_ℂ = 0 :=
  inner_self_antiunitary_of_sq_neg_one Θ hΘ ψ

/-- **The time-reversed state has the same energy**: if the symmetric operator `A` commutes with
`Θ` and `Aψ = Eψ`, then `A Θψ = E Θψ`. -/
theorem eigen_timeReversed {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric) (hc : ∀ x, Θ (A x) = A (Θ x))
    {E : ℂ} {ψ : H} (h : A ψ = E • ψ) : A (Θ ψ) = E • Θ ψ := by
  rcases eq_or_ne ψ 0 with h0 | h0
  · simp [h0]
  have hE : conj E = E :=
    hA.conj_eigenvalue_eq_self (hasEigenvalue_of_hasEigenvector
      ⟨mem_eigenspace_iff.2 h, h0⟩)
  rw [← hc, h, Θ.map_smulₛₗ, hE]

/-- **Kramers' theorem**: if `Θ² = -1` and `A` commutes with `Θ`, every finite-dimensional
eigenspace of the symmetric operator `A` has even dimension. -/
theorem even_finrank_eigenspace (hΘ : ∀ x, Θ (Θ x) = -x) {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric)
    (hc : ∀ x, Θ (A x) = A (Θ x)) (E : ℂ) [FiniteDimensional ℂ (eigenspace A E)] :
    Even (finrank ℂ (eigenspace A E)) :=
  even_finrank_of_antiunitary_mem Θ hΘ _ fun _ hx =>
    mem_eigenspace_iff.2 (eigen_timeReversed hA hc (mem_eigenspace_iff.1 hx))

/-- **A state is never the only one of its energy**: `Θψ` is a nonzero state of the same energy,
orthogonal to `ψ`, and the two are linearly independent. -/
theorem exists_kramers_partner (hΘ : ∀ x, Θ (Θ x) = -x) {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric)
    (hc : ∀ x, Θ (A x) = A (Θ x)) {E : ℂ} {ψ : H} (h : A ψ = E • ψ) (h0 : ψ ≠ 0) :
    A (Θ ψ) = E • Θ ψ ∧ ⟪ψ, Θ ψ⟫_ℂ = 0 ∧ LinearIndependent ℂ ![ψ, Θ ψ] := by
  have hΘψ : Θ ψ ≠ 0 := (map_ne_zero_iff Θ Θ.injective).2 h0
  have horth := inner_timeReversed hΘ ψ
  refine ⟨eigen_timeReversed hA hc h, horth,
    linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℂ) (fun i => ?_) fun i j hij => ?_⟩
  · fin_cases i
    exacts [h0, hΘψ]
  · fin_cases i <;> fin_cases j
    exacts [(hij rfl).elim, horth, inner_eq_zero_symm.1 horth, (hij rfl).elim]

/-- **No backscattering**: a symmetric perturbation that commutes with `Θ` has no matrix element
between a state and its time-reversed state. -/
theorem inner_timeReversed_perturbation (hΘ : ∀ x, Θ (Θ x) = -x) {V : H →ₗ[ℂ] H}
    (hV : V.IsSymmetric) (hc : ∀ x, Θ (V x) = V (Θ x)) (ψ : H) : ⟪Θ ψ, V ψ⟫_ℂ = 0 := by
  have h := inner_antiunitary Θ (V ψ) (Θ ψ)
  rw [hc, hΘ, inner_neg_right, hV] at h
  exact CharZero.neg_eq_self_iff.1 h

/-- **No splitting in first order**: the perturbation has the same expectation value in both
states of a pair. -/
theorem inner_perturbation_timeReversed {V : H →ₗ[ℂ] H} (hV : V.IsSymmetric)
    (hc : ∀ x, Θ (V x) = V (Θ x)) (ψ : H) : ⟪Θ ψ, V (Θ ψ)⟫_ℂ = ⟪ψ, V ψ⟫_ℂ := by
  rw [← hc, inner_antiunitary, hV]

end PhysicsMath.QuantumMechanics.TimeReversal
