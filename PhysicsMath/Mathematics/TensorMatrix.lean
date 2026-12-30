module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Tensor products of matrices and the Levi-Civita tensor

The tensor product `⊗ᵢ Mᵢ` of square matrices, as a matrix whose indices are words
`a : ι → α`, and the Levi-Civita tensor `ε`, which a tensor power `M ⊗ ⋯ ⊗ M` multiplies by
`det M`. Pure mathematics; no physical assumption is used.

## Main definitions
- `tensorMatrix M`: the matrix with the entries `∏ i, M i (a i) (b i)`
- `leviCivita a`: the determinant of the rows `a` of the identity matrix

## Main results
- `tensorMatrix_mul`, `tensorMatrix_one`: the tensor product is multiplicative
- `tensorMatrix_mulVec_leviCivita`: `(M ⊗ ⋯ ⊗ M) ε = det M ε`
- `leviCivita_comp_perm`: `ε` is antisymmetric
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix

variable {ι α R : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [CommRing R]

/-- The tensor product `⊗ᵢ Mᵢ` of the matrices `M i`. -/
def tensorMatrix (M : ι → Matrix α α R) : Matrix (ι → α) (ι → α) R :=
  Matrix.of fun a b => ∏ i, M i (a i) (b i)

omit [DecidableEq ι] [Fintype α] [DecidableEq α] in
theorem tensorMatrix_apply (M : ι → Matrix α α R) (a b : ι → α) :
    tensorMatrix M a b = ∏ i, M i (a i) (b i) := rfl

omit [DecidableEq α] in
theorem tensorMatrix_mul (M N : ι → Matrix α α R) :
    tensorMatrix (fun i => M i * N i) = tensorMatrix M * tensorMatrix N := by
  ext a b
  simp only [tensorMatrix_apply, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

omit [DecidableEq ι] [Fintype α] in
theorem tensorMatrix_one : tensorMatrix (fun _ : ι => (1 : Matrix α α R)) = 1 := by
  ext a b
  rw [tensorMatrix_apply, Matrix.one_apply]
  split_ifs with h
  · subst h
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

omit [DecidableEq α] [Fintype α] [DecidableEq ι] in
theorem tensorMatrix_smul (c : ι → R) (M : ι → Matrix α α R) :
    tensorMatrix (fun i => c i • M i) = (∏ i, c i) • tensorMatrix M := by
  ext a b
  simp only [tensorMatrix_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

omit [DecidableEq α] [Fintype α] [DecidableEq ι] in
/-- A ring homomorphism acts on a tensor product factor by factor. -/
theorem map_tensorMatrix {S : Type*} [CommRing S] (f : R →+* S) (M : ι → Matrix α α R) :
    (tensorMatrix M).map f = tensorMatrix fun i => (M i).map f := by
  ext a b
  simp [tensorMatrix_apply]

omit [DecidableEq α] [Fintype α] [DecidableEq ι] in
theorem conjTranspose_tensorMatrix [StarRing R] (M : ι → Matrix α α R) :
    (tensorMatrix M)ᴴ = tensorMatrix fun i => (M i)ᴴ := by
  ext a b
  simp [tensorMatrix_apply, conjTranspose_apply]

/-- The **Levi-Civita tensor**: the determinant of the rows `a` of the identity matrix. It is the
sign of `a` if `a` is a permutation, and zero otherwise. -/
def leviCivita (a : ι → ι) : R :=
  ((1 : Matrix ι ι R).submatrix a id).det

@[simp]
theorem leviCivita_id : leviCivita (R := R) (id : ι → ι) = 1 := by
  rw [leviCivita, submatrix_id_id, det_one]

/-- `ε` is antisymmetric. -/
theorem leviCivita_comp_perm (a : ι → ι) (π : Equiv.Perm ι) :
    leviCivita (R := R) (a ∘ π) = Equiv.Perm.sign π * leviCivita a := by
  rw [leviCivita, leviCivita, ← det_permute]
  rfl

theorem det_submatrix_eq_leviCivita_mul (M : Matrix ι ι R) (a : ι → ι) :
    (M.submatrix a id).det = leviCivita a * M.det := by
  rw [leviCivita, ← det_mul]
  congr 1
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply]

/-- **The tensor power of a matrix multiplies `ε` by the determinant.** -/
theorem tensorMatrix_mulVec_leviCivita (M : Matrix ι ι R) :
    tensorMatrix (fun _ : ι => M) *ᵥ leviCivita = M.det • leviCivita := by
  funext a
  have hrows : (M.submatrix a id : ι → ι → R)
      = fun i => ∑ k, M (a i) k • (1 : Matrix ι ι R) k := by
    funext i j
    simp [Finset.sum_apply, Matrix.one_apply]
  have key : (M.submatrix a id).det = ∑ b : ι → ι, (∏ i, M (a i) (b i)) * leviCivita b := by
    change detRowAlternating (M.submatrix a id : ι → ι → R) = _
    rw [hrows, ← AlternatingMap.coe_multilinearMap, MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
    rfl
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, ← det_submatrix_eq_leviCivita_mul, key]
  rfl

end PhysicsMath.Mathematics
