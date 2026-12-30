module

public import PhysicsMath.Mathematics.GramDeterminant
public import PhysicsMath.QuantumMechanics.ManyElectrons.Basic

/-!
# Slater determinants

The wave function `ψ(x_1, …, x_N) = det(φ_i(x_j))/√N!` of `N` orthonormal orbitals is a state of
`N` electrons. The orbitals are the columns of a matrix `Φ : Matrix X (Fin N) ℂ`, and they are
orthonormal exactly if `Φᴴ Φ = 1`.

## Physical assumptions
Those of `Basic.lean`.

## Main definitions
- `slater Φ`: the Slater determinant of the orbitals

## Main results
- `isState_slater`: it is antisymmetric and normalized
- `exists_isState`: there are states as soon as `N ≤ |X|`

## References
- V. Fock, *Näherungsmethode zur Lösung des quantenmechanischen Mehrkörperproblems*,
  Z. Phys. 61, 126 (1930)
-/

@[expose] public section

namespace PhysicsMath.QuantumMechanics.ManyElectrons

open Finset Matrix
open scoped ComplexConjugate

variable {N : ℕ} {X : Type*} {Φ : Matrix X (Fin N) ℂ}

/-- The **Slater determinant** `det(φ_i(x_j))/√N!` of the orbitals `φ_i`, the columns of `Φ`. -/
noncomputable def slater (Φ : Matrix X (Fin N) ℂ) (c : Fin N → X) : ℂ :=
  (Φ.submatrix c id).det / √N.factorial

theorem isAntisymmetric_slater (Φ : Matrix X (Fin N) ℂ) : IsAntisymmetric (slater Φ) := by
  intro i j hij c
  have h : Φ.submatrix (c ∘ Equiv.swap i j) id
      = (Φ.submatrix c id).submatrix (Equiv.swap i j) id := rfl
  rw [slater, slater, h, det_permute, Equiv.Perm.sign_swap hij]
  push_cast
  ring

variable [Fintype X]

/-- **The Slater determinant of orthonormal orbitals is a state.** -/
theorem isState_slater (hΦ : Φᴴ * Φ = 1) : IsState (slater Φ) := by
  refine ⟨isAntisymmetric_slater Φ, ?_⟩
  have cb := PhysicsMath.Mathematics.factorial_mul_det_mul Φᴴ Φ
  rw [hΦ, det_one, mul_one] at cb
  have h : ∀ c : Fin N → X, ((‖slater Φ c‖ ^ 2 : ℝ) : ℂ)
      = (Φᴴ.submatrix id c).det * (Φ.submatrix c id).det / N.factorial := fun c => by
    rw [← conjTranspose_submatrix, det_conjTranspose, Complex.ofReal_pow, ← Complex.conj_mul',
      slater, map_div₀, Complex.conj_ofReal, div_mul_div_comm, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast, Complex.star_def]
  refine Complex.ofReal_injective ?_
  rw [Complex.ofReal_sum, sum_congr rfl fun c _ => h c, ← sum_div, ← cb, Complex.ofReal_one,
    div_self (Nat.cast_ne_zero.2 N.factorial_ne_zero)]

/-- **There are states of `N` electrons** if there are at least `N` basis states. -/
theorem exists_isState [DecidableEq X] (hN : N ≤ Fintype.card X) :
    ∃ ψ : (Fin N → X) → ℂ, IsState ψ := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin N) (β := X) (by simpa using hN)
  refine ⟨slater ((1 : Matrix X X ℂ).submatrix id f), isState_slater ?_⟩
  rw [conjTranspose_submatrix, conjTranspose_one, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
    one_mul, submatrix_one _ f.injective]

end PhysicsMath.QuantumMechanics.ManyElectrons
