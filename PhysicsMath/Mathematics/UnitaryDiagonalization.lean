module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Two unitary diagonalizations of the same matrix

If `U₁ diag(x) U₁ᴴ = U₂ diag(y) U₂ᴴ` with unitary `U₁`, `U₂`, then `x` and `y` are the same up to
their order, every function of the matrix may be computed with either diagonalization, and for
equal and different eigenvalues `x = y` the columns of `U₁` and `U₂` differ by phases only.

## Main results
- `conj_diagonal_congr`: `U₁ f(x) U₁ᴴ = U₂ f(y) U₂ᴴ` for every function `f`
- `exists_eq_mul_diagonal_exp`: `U₂ = U₁ diag(e^{iφ})` for different eigenvalues
- `map_univ_eq_of_conj_diagonal_eq`: the eigenvalues with their multiplicities agree
-/

@[expose] public section

open Matrix Complex Polynomial
open scoped ComplexConjugate

namespace PhysicsMath.Mathematics

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U U₁ U₂ : Matrix ι ι ℂ} {x y : ι → ℂ}

private theorem diagonal_mul_eq_mul_diagonal (hU₁ : U₁ ∈ unitaryGroup ι ℂ)
    (hU₂ : U₂ ∈ unitaryGroup ι ℂ)
    (h : U₁ * diagonal x * U₁ᴴ = U₂ * diagonal y * U₂ᴴ) :
    diagonal x * (U₁ᴴ * U₂) = U₁ᴴ * U₂ * diagonal y := by
  have h₁ : U₁ᴴ * U₁ = 1 := mem_unitaryGroup_iff'.1 hU₁
  have h₂ : U₂ᴴ * U₂ = 1 := mem_unitaryGroup_iff'.1 hU₂
  have e := congrArg (fun M => U₁ᴴ * M * U₂) h
  simpa only [Matrix.mul_assoc, h₂, Matrix.mul_one, ← Matrix.mul_assoc U₁ᴴ U₁, h₁,
    Matrix.one_mul] using e

/-- **A function of a diagonalizable matrix** does not depend on the diagonalization. -/
theorem conj_diagonal_congr (hU₁ : U₁ ∈ unitaryGroup ι ℂ) (hU₂ : U₂ ∈ unitaryGroup ι ℂ)
    (h : U₁ * diagonal x * U₁ᴴ = U₂ * diagonal y * U₂ᴴ) (f : ℂ → ℂ) :
    U₁ * diagonal (fun i => f (x i)) * U₁ᴴ = U₂ * diagonal (fun i => f (y i)) * U₂ᴴ := by
  have h₁ : U₁ * U₁ᴴ = 1 := mem_unitaryGroup_iff.1 hU₁
  have h₂ : U₂ * U₂ᴴ = 1 := mem_unitaryGroup_iff.1 hU₂
  obtain ⟨W, hW⟩ : ∃ W, W = U₁ᴴ * U₂ := ⟨_, rfl⟩
  have hcomm := diagonal_mul_eq_mul_diagonal hU₁ hU₂ h
  rw [← hW] at hcomm
  have hf : diagonal (fun i => f (x i)) * W = W * diagonal (fun i => f (y i)) := by
    ext i j
    have e := congrFun (congrFun hcomm i) j
    rw [diagonal_mul, mul_diagonal] at e
    rw [diagonal_mul, mul_diagonal]
    by_cases hW0 : W i j = 0
    · rw [hW0, mul_zero, zero_mul]
    · have hxy : x i = y j := mul_right_cancel₀ hW0 (e.trans (mul_comm _ _))
      rw [hxy, mul_comm]
  have hWU : U₁ * W = U₂ := by rw [hW, ← Matrix.mul_assoc, h₁, Matrix.one_mul]
  have hUW : W * U₂ᴴ = U₁ᴴ := by rw [hW, Matrix.mul_assoc, h₂, Matrix.mul_one]
  calc U₁ * diagonal (fun i => f (x i)) * U₁ᴴ
      = U₁ * (diagonal (fun i => f (x i)) * W) * U₂ᴴ := by
        rw [← hUW]; simp only [Matrix.mul_assoc]
    _ = U₂ * diagonal (fun i => f (y i)) * U₂ᴴ := by
        rw [hf, ← Matrix.mul_assoc, hWU]

/-- A diagonal matrix of phases is unitary. -/
theorem diagonal_exp_mem_unitaryGroup (φ : ι → ℝ) :
    diagonal (fun i => exp (I * φ i)) ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
    ← diagonal_one]
  refine congrArg diagonal (funext fun i => ?_)
  rw [Pi.star_apply, star_def, ← exp_conj, map_mul, conj_I, conj_ofReal, ← exp_add, neg_mul,
    add_neg_cancel, exp_zero]

/-- **Different eigenvalues**: two diagonalizations differ by the phases of the eigenvectors. -/
theorem exists_eq_mul_diagonal_exp (hU₁ : U₁ ∈ unitaryGroup ι ℂ)
    (hU₂ : U₂ ∈ unitaryGroup ι ℂ) (hx : Function.Injective x)
    (h : U₁ * diagonal x * U₁ᴴ = U₂ * diagonal x * U₂ᴴ) :
    ∃ φ : ι → ℝ, U₂ = U₁ * diagonal (fun i => exp (I * φ i)) := by
  obtain ⟨W, hW⟩ : ∃ W, W = U₁ᴴ * U₂ := ⟨_, rfl⟩
  have hcomm := diagonal_mul_eq_mul_diagonal hU₁ hU₂ h
  rw [← hW] at hcomm
  have hoff : ∀ i j, i ≠ j → W i j = 0 := by
    intro i j hij
    have e := congrFun (congrFun hcomm i) j
    rw [diagonal_mul, mul_diagonal, mul_comm (W i j)] at e
    exact not_not.1 fun hW0 => hij (hx (mul_right_cancel₀ hW0 e))
  have hdiag : W = diagonal (fun i => W i i) := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · rw [diagonal_apply_eq]
    · rw [diagonal_apply_ne _ hij, hoff i j hij]
  have hWmem : W ∈ unitaryGroup ι ℂ := by
    rw [hW, ← star_eq_conjTranspose]
    exact mul_mem (Unitary.star_mem hU₁) hU₂
  have hnorm : ∀ i, ‖W i i‖ = 1 := by
    intro i
    have e : (W * Wᴴ) i i = 1 := by
      rw [← star_eq_conjTranspose, mem_unitaryGroup_iff.1 hWmem, one_apply_eq]
    rw [hdiag, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_apply_eq, Pi.star_apply,
      star_def, mul_conj, ofReal_eq_one, normSq_eq_norm_sq] at e
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 e
  refine ⟨fun i => arg (W i i), ?_⟩
  have hphase : (fun i => exp (I * arg (W i i))) = fun i => W i i := funext fun i => by
    have e := norm_mul_exp_arg_mul_I (W i i)
    rwa [hnorm, ofReal_one, one_mul, mul_comm] at e
  rw [hphase, ← hdiag, hW, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
    mem_unitaryGroup_iff.1 hU₁, Matrix.one_mul]

private theorem charpoly_conj_diagonal (hU : U ∈ unitaryGroup ι ℂ) :
    (U * diagonal x * Uᴴ).charpoly = ∏ i, (X - C (x i)) := by
  rw [charpoly_mul_comm, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
    mem_unitaryGroup_iff'.1 hU, Matrix.one_mul, charpoly_diagonal]

/-- The eigenvalues of the two diagonalizations agree, with their multiplicities. -/
theorem map_univ_eq_of_conj_diagonal_eq (hU₁ : U₁ ∈ unitaryGroup ι ℂ)
    (hU₂ : U₂ ∈ unitaryGroup ι ℂ) (h : U₁ * diagonal x * U₁ᴴ = U₂ * diagonal y * U₂ᴴ) :
    Finset.univ.val.map x = Finset.univ.val.map y := by
  have e := congrArg charpoly h
  rw [charpoly_conj_diagonal hU₁, charpoly_conj_diagonal hU₂] at e
  have hr : ∀ z : ι → ℂ, (∏ i, (X - C (z i))).roots = Finset.univ.val.map z := fun z => by
    rw [Finset.prod_eq_multiset_prod,
      ← roots_multiset_prod_X_sub_C (Finset.univ.val.map z), Multiset.map_map]
    rfl
  rw [← hr x, ← hr y, e]

end PhysicsMath.Mathematics
