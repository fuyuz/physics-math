module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# The singular value decomposition of a square matrix

Every square complex matrix is `M = U D Vᴴ` with unitary matrices `U`, `V` and a diagonal matrix
`D` with entries `≥ 0`. The columns of `V` are eigenvectors of `Mᴴ M`; the vectors `M v_i` are
orthogonal, and those that do not vanish, divided by their norm, are extended to the orthonormal
basis of the columns of `U`.

## Main results
- `exists_unitary_diagonal_unitary`: the decomposition
-/

@[expose] public section

open Matrix Complex
open scoped ComplexConjugate ComplexOrder InnerProductSpace

namespace PhysicsMath.Mathematics

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Singular value decomposition**: `M = U diag(d) Vᴴ` with unitary `U`, `V` and `d ≥ 0`. -/
theorem exists_unitary_diagonal_unitary (M : Matrix n n ℂ) :
    ∃ (U V : Matrix n n ℂ) (d : n → ℝ), U ∈ unitaryGroup n ℂ ∧ V ∈ unitaryGroup n ℂ ∧
      (∀ i, 0 ≤ d i) ∧ M = U * diagonal (fun i => (d i : ℂ)) * Vᴴ := by
  have hA : (Mᴴ * M).IsHermitian := isHermitian_conjTranspose_mul_self M
  set V : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ) with hVdef
  have hV : V ∈ unitaryGroup n ℂ := hA.eigenvectorUnitary.2
  set ev := hA.eigenvalues with hev
  have hev0 : ∀ i, 0 ≤ ev i := eigenvalues_conjTranspose_mul_self_nonneg M
  set B := M * V with hB
  have hBB : Bᴴ * B = diagonal (fun i => (ev i : ℂ)) := by
    have h := hA.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    rw [hB, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᴴ, ← Matrix.mul_assoc]
    exact h
  set b : n → EuclideanSpace ℂ n := fun i => WithLp.toLp 2 (fun k => B k i) with hb
  have hinner : ∀ i j, ⟪b i, b j⟫_ℂ = if i = j then (ev i : ℂ) else 0 := by
    intro i j
    have h := congrFun (congrFun hBB i) j
    rw [Matrix.mul_apply, diagonal_apply] at h
    rw [← h, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ => by
      rw [RCLike.inner_apply, conjTranspose_apply, star_def, mul_comm]
  set s : Set n := {i | ev i ≠ 0} with hs
  set v : n → EuclideanSpace ℂ n := fun i => ((√(ev i))⁻¹ : ℂ) • b i with hv
  have hsq : ∀ i, (√(ev i) : ℂ) * (√(ev i) : ℂ) = ev i := fun i => by
    rw [← ofReal_mul, Real.mul_self_sqrt (hev0 i)]
  have hne : ∀ i ∈ s, (√(ev i) : ℂ) ≠ 0 := fun i hi =>
    ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (lt_of_le_of_ne (hev0 i) (Ne.symm hi)))
  have hon : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.domRestrict_apply, hv, inner_smul_left, inner_smul_right, hinner, map_inv₀,
      conj_ofReal, Subtype.mk.injEq]
    split_ifs with h
    · subst h
      have := hne i hi
      rw [← hsq i]
      field_simp
    · simp
  obtain ⟨u, hu⟩ := hon.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℂ) (ι := n))
  set U : Matrix n n ℂ := (EuclideanSpace.basisFun n ℂ).toBasis.toMatrix u.toBasis with hUdef
  have hU : U ∈ unitaryGroup n ℂ :=
    (EuclideanSpace.basisFun n ℂ).toMatrix_orthonormalBasis_mem_unitary u
  have hUapp : ∀ k i, U k i = u i k := fun k i => rfl
  have hcol : ∀ i, b i = (√(ev i) : ℂ) • u i := by
    intro i
    by_cases hi : i ∈ s
    · rw [hu i hi, hv, smul_smul, mul_inv_cancel₀ (hne i hi), one_smul]
    · have h0 : ev i = 0 := not_not.1 hi
      have : b i = 0 := by
        rw [← inner_self_eq_zero (𝕜 := ℂ), hinner, ite_eq_left rfl, h0, ofReal_zero]
      rw [this, h0, Real.sqrt_zero, ofReal_zero, zero_smul]
  have hBU : B = U * diagonal (fun i => (√(ev i) : ℂ)) := by
    ext k i
    rw [mul_diagonal, hUapp, mul_comm]
    have h := congrArg (fun x : EuclideanSpace ℂ n => x k) (hcol i)
    simpa [hb] using h
  refine ⟨U, V, fun i => √(ev i), hU, hV, fun i => Real.sqrt_nonneg _, ?_⟩
  rw [← hBU, hB, Matrix.mul_assoc, ← star_eq_conjTranspose, mem_unitaryGroup_iff.1 hV,
    Matrix.mul_one]

end PhysicsMath.Mathematics
