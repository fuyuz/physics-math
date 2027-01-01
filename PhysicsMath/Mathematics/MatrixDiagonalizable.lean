module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Diagonalizable matrices

When a complex matrix has a basis of eigenvectors: the criterion for `2 × 2` matrices, and for a
real spectrum the criterion of a positive definite `η` with `η M = Mᴴ η`. Pure linear algebra; no
physical assumption is used.

## Main definitions
- `IsDiagonalizable M`, `HasRealDiagonalization M`

## Main results
- `isDiagonalizable_fin_two_iff`: a `2 × 2` matrix is diagonalizable iff its discriminant does
  not vanish or it is a multiple of the identity
- `hasRealDiagonalization_iff_exists_posDef`

## References
- A. Mostafazadeh, *Pseudo-Hermiticity versus PT symmetry: The necessary condition for the reality
  of the spectrum of a non-Hermitian Hamiltonian*, J. Math. Phys. **43**, 205 (2002)
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace PhysicsMath.Mathematics

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- `M` has a basis of eigenvectors, the columns of `P`. -/
def IsDiagonalizable (M : Matrix m m ℂ) : Prop :=
  ∃ P : Matrix m m ℂ, IsUnit P.det ∧ ∃ d : m → ℂ, M * P = P * diagonal d

/-- `M` has a basis of eigenvectors with real eigenvalues. -/
def HasRealDiagonalization (M : Matrix m m ℂ) : Prop :=
  ∃ P : Matrix m m ℂ, IsUnit P.det ∧ ∃ d : m → ℝ, M * P = P * diagonal fun i => (d i : ℂ)

theorem HasRealDiagonalization.isDiagonalizable {M : Matrix m m ℂ}
    (h : HasRealDiagonalization M) : IsDiagonalizable M := by
  obtain ⟨P, hP, d, h⟩ := h
  exact ⟨P, hP, _, h⟩

/-- **A `2 × 2` matrix is diagonalizable iff its discriminant does not vanish or it is a multiple
of the identity.** -/
theorem isDiagonalizable_fin_two_iff (M : Matrix (Fin 2) (Fin 2) ℂ) :
    IsDiagonalizable M ↔ M.trace ^ 2 - 4 * M.det ≠ 0 ∨ ∃ c : ℂ, M = scalar (Fin 2) c := by
  constructor
  · rintro ⟨P, hP, d, h⟩
    refine or_iff_not_imp_left.mpr fun h0 => ?_
    rw [not_not] at h0
    have hM : M = P * diagonal d * P⁻¹ := by rw [← h, mul_nonsing_inv_cancel_right _ _ hP]
    have htr : M.trace = d 0 + d 1 := by
      rw [hM, trace_mul_cycle, nonsing_inv_mul _ hP, one_mul, trace_diagonal, Fin.sum_univ_two]
    have hdet : M.det = d 0 * d 1 := by
      have := congrArg det h
      rw [det_mul, det_mul, mul_comm P.det, det_diagonal, Fin.prod_univ_two] at this
      exact hP.mul_right_cancel this
    have hd : d 1 = d 0 := by
      rw [htr, hdet] at h0
      have : (d 1 - d 0) ^ 2 = 0 := by linear_combination h0
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)
    have hdiag : diagonal d = scalar (Fin 2) (d 0) := by
      rw [scalar_apply]
      congr 1
      funext i
      fin_cases i
      · rfl
      · exact hd
    refine ⟨d 0, ?_⟩
    rw [hM, hdiag, ← (scalar_commute (d 0) (Commute.all _) P).eq,
      mul_nonsing_inv_cancel_right _ _ hP]
  · rintro (h | ⟨c, rfl⟩)
    swap
    · exact ⟨1, by simp, fun _ => c, by rw [mul_one, one_mul, scalar_apply]⟩
    obtain ⟨s, hs⟩ := IsAlgClosed.isSquare (M.trace ^ 2 - 4 * M.det)
    have hs0 : s ≠ 0 := fun h0 => h (by rw [hs, h0, mul_zero])
    set l : Fin 2 → ℂ := ![(M.trace + s) / 2, (M.trace - s) / 2] with hl
    have hinj : Function.Injective l := by
      have h01 : l 0 ≠ l 1 := fun h0 => hs0 (by
        simp only [hl, cons_val_zero, cons_val_one] at h0
        linear_combination h0)
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij h01
      · exact absurd hij.symm h01
      · rfl
    have hroot : ∀ i, (scalar (Fin 2) (l i) - M).det = 0 := fun i => by
      rw [← eval_charpoly, charpoly_fin_two]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      fin_cases i <;>
        · simp only [hl, Fin.zero_eta, Fin.mk_one, cons_val_zero, cons_val_one,
            cons_val_fin_one]
          linear_combination (-1 / 4 : ℂ) * hs
    choose v hv0 hv using fun i => exists_mulVec_eq_zero_iff.mpr (hroot i)
    have heig : ∀ i, M *ᵥ v i = l i • v i := fun i => by
      have := hv i
      rw [sub_mulVec, sub_eq_zero, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec,
        one_mulVec] at this
      exact this.symm
    have hli : LinearIndependent ℂ v :=
      Module.End.eigenvectors_linearIndependent' (toLin' M) l hinj v fun i =>
        ⟨Module.End.mem_eigenspace_iff.mpr (by rw [toLin'_apply', mulVecLin_apply, heig]), hv0 i⟩
    refine ⟨(of v)ᵀ, ?_, l, ?_⟩
    · rw [← isUnit_iff_isUnit_det, ← linearIndependent_col_iff_isUnit]
      exact hli
    · ext i j
      rw [mul_diagonal]
      have := congrFun (heig j) i
      rw [Pi.smul_apply, smul_eq_mul, mul_comm] at this
      exact this

/-- **A matrix has a real spectrum and a basis of eigenvectors iff it is self-adjoint for some
scalar product**: there is a positive definite `η` with `η M = Mᴴ η`. -/
theorem hasRealDiagonalization_iff_exists_posDef (M : Matrix m m ℂ) :
    HasRealDiagonalization M ↔ ∃ η : Matrix m m ℂ, η.PosDef ∧ η * M = Mᴴ * η := by
  constructor
  · rintro ⟨P, hP, d, h⟩
    set D := diagonal fun i => (d i : ℂ) with hD
    have hDH : Dᴴ = D := by
      rw [hD, diagonal_conjTranspose]
      congr 1
      funext i
      exact Complex.conj_ofReal _
    have hM : M = P * D * P⁻¹ := by rw [← h, mul_nonsing_inv_cancel_right _ _ hP]
    have hPH : (P⁻¹)ᴴ * Pᴴ = 1 := by
      rw [← conjTranspose_mul, mul_nonsing_inv _ hP, conjTranspose_one]
    refine ⟨(P⁻¹)ᴴ * P⁻¹, PosDef.conjTranspose_mul_self _
      (mulVec_injective_of_isUnit ((isUnit_nonsing_inv_iff).mpr
        ((isUnit_iff_isUnit_det _).mpr hP))), ?_⟩
    have e1 : (P⁻¹)ᴴ * P⁻¹ * M = (P⁻¹)ᴴ * D * P⁻¹ := by
      rw [hM]
      simp only [Matrix.mul_assoc]
      rw [nonsing_inv_mul_cancel_left _ _ hP]
    have e2 : Mᴴ * ((P⁻¹)ᴴ * P⁻¹) = (P⁻¹)ᴴ * D * P⁻¹ := by
      rw [hM, conjTranspose_mul, conjTranspose_mul, hDH]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Pᴴ, show Pᴴ * (P⁻¹)ᴴ = 1 by
        rw [← conjTranspose_mul, nonsing_inv_mul _ hP, conjTranspose_one], Matrix.one_mul]
    rw [e1, e2]
  · rintro ⟨η, hη, h⟩
    open MatrixOrder in
    obtain ⟨S, hS, hη'⟩ :=
      CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hη.isStrictlyPositive
    rw [star_eq_conjTranspose] at hη'
    have hSd : IsUnit S.det := (isUnit_iff_isUnit_det _).mp hS
    have hSH : (S⁻¹)ᴴ * Sᴴ = 1 := by
      rw [← conjTranspose_mul, mul_nonsing_inv _ hSd, conjTranspose_one]
    set K := S * M * S⁻¹ with hK
    have hKH : K.IsHermitian := by
      have e : Mᴴ * Sᴴ = η * M * S⁻¹ := by
        rw [h, hη', ← Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ hSd]
      rw [IsHermitian, hK, conjTranspose_mul, conjTranspose_mul, e, hη']
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (S⁻¹)ᴴ, hSH, Matrix.one_mul]
    set U : Matrix m m ℂ := (hKH.eigenvectorUnitary : Matrix m m ℂ) with hU
    have hUd : IsUnit U.det :=
      (isUnit_iff_isUnit_det _).mp (Unitary.toUnits hKH.eigenvectorUnitary).isUnit
    have hKU : K * U = U * diagonal fun i => (hKH.eigenvalues i : ℂ) := by
      have h1 : star U * U = 1 := Unitary.coe_star_mul_self _
      have h2 : U * star U = 1 := Unitary.coe_mul_star_self _
      have h3 := hKH.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply, ← hU] at h3
      conv_lhs => rw [h3]
      rw [Matrix.mul_assoc, h1, Matrix.mul_one]
      rfl
    refine ⟨S⁻¹ * U, ?_, hKH.eigenvalues, ?_⟩
    · rw [det_mul]
      exact (isUnit_nonsing_inv_det _ hSd).mul hUd
    · have e : M * S⁻¹ = S⁻¹ * K := by
        rw [hK]
        simp only [Matrix.mul_assoc]
        rw [nonsing_inv_mul_cancel_left _ _ hSd]
      rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, hKU, Matrix.mul_assoc]

end PhysicsMath.Mathematics
