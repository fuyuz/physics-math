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
- `exists_singular_pairs_of_det_ne_zero`: an invertible real matrix, by pairs of singular vectors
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

/-- Orthonormal vectors that are as many as the dimension are complete. -/
private theorem sum_mul_eq_ite_of_orthonormal {w : n → n → ℝ}
    (hw : ∀ a b, w a ⬝ᵥ w b = if a = b then 1 else 0) (i j : n) :
    ∑ a, w a i * w a j = if i = j then 1 else 0 := by
  have h1 : (Matrix.of w : Matrix n n ℝ) * (Matrix.of w : Matrix n n ℝ)ᵀ = 1 := by
    ext a b
    rw [Matrix.one_apply]
    exact hw a b
  have h2 := Matrix.ext_iff.2 (mul_eq_one_comm.1 h1) i j
  simpa only [Matrix.mul_apply, transpose_apply, of_apply, Matrix.one_apply] using h2

/-- **Singular value decomposition of an invertible real matrix**: there are orthonormal bases
with `M v_a = λ_a u_a` and `Mᵀ u_a = λ_a v_a` and `λ_a > 0`. -/
theorem exists_singular_pairs_of_det_ne_zero (M : Matrix n n ℝ) (hM : M.det ≠ 0) :
    ∃ (u v : n → n → ℝ) (l : n → ℝ),
      (∀ a, 0 < l a) ∧ (∀ a b, u a ⬝ᵥ u b = if a = b then 1 else 0)
        ∧ (∀ a b, v a ⬝ᵥ v b = if a = b then 1 else 0)
        ∧ (∀ a, M *ᵥ v a = l a • u a) ∧ (∀ a, Mᵀ *ᵥ u a = l a • v a)
        ∧ (∀ i j, ∑ a, u a i * u a j = if i = j then 1 else 0)
        ∧ ∀ i j, ∑ a, v a i * v a j = if i = j then 1 else 0 := by
  set G := Mᵀ * M with hG
  have hGh : G.IsHermitian := by
    rw [hG, ← conjTranspose_eq_transpose_of_trivial]
    exact isHermitian_conjTranspose_mul_self M
  set v : n → n → ℝ := fun a => ⇑(hGh.eigenvectorBasis a) with hv
  set μ := hGh.eigenvalues with hμ
  have hvv : ∀ a b, v a ⬝ᵥ v b = if a = b then 1 else 0 := by
    intro a b
    have h1 := orthonormal_iff_ite.mp hGh.eigenvectorBasis.orthonormal a b
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h1
    exact h1
  have hGv : ∀ a, G *ᵥ v a = μ a • v a := fun a => hGh.mulVec_eigenvectorBasis a
  have hMv : ∀ a b, (M *ᵥ v a) ⬝ᵥ (M *ᵥ v b) = μ b * if a = b then 1 else 0 := by
    intro a b
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, ← hG, hGv, smul_dotProduct,
      smul_eq_mul, hvv]
    by_cases hab : a = b
    · rw [hab]
    · rw [ite_eq_right hab, mul_zero, mul_zero]
  have hμ0 : ∀ a, 0 < μ a := by
    intro a
    have h1 := hMv a a
    rw [ite_eq_left rfl, mul_one] at h1
    have hv0 : v a ≠ 0 := fun e => by
      have := hvv a a
      rw [e, zero_dotProduct, ite_eq_left rfl] at this
      exact zero_ne_one this
    have hMv0 : M *ᵥ v a ≠ 0 := fun e => hM (exists_mulVec_eq_zero_iff.mp ⟨v a, hv0, e⟩)
    have := dotProduct_star_self_pos_iff.mpr hMv0
    rwa [star_trivial, h1] at this
  set l : n → ℝ := fun a => √(μ a) with hl
  have hl0 : ∀ a, 0 < l a := fun a => Real.sqrt_pos.mpr (hμ0 a)
  have hll : ∀ a, l a * l a = μ a := fun a => Real.mul_self_sqrt (hμ0 a).le
  set u : n → n → ℝ := fun a => (l a)⁻¹ • (M *ᵥ v a) with hu
  have huu : ∀ a b, u a ⬝ᵥ u b = if a = b then 1 else 0 := by
    intro a b
    simp only [hu, smul_dotProduct, dotProduct_smul, smul_eq_mul, hMv]
    split_ifs with hab
    · subst hab
      rw [mul_one, ← hll]
      have := (hl0 a).ne'
      field_simp
    · simp
  refine ⟨u, v, l, hl0, huu, hvv, fun a => ?_, fun a => ?_, sum_mul_eq_ite_of_orthonormal huu,
    sum_mul_eq_ite_of_orthonormal hvv⟩
  · simp only [hu]
    rw [smul_inv_smul₀ (hl0 a).ne']
  · simp only [hu]
    rw [mulVec_smul, mulVec_mulVec, ← hG, hGv, smul_smul, ← hll]
    congr 1
    have := (hl0 a).ne'
    field_simp

end PhysicsMath.Mathematics
