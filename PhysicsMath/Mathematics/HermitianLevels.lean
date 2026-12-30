module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Sums over the eigenvalues of a Hermitian matrix

Sums `∑ f(λ_i)` over the eigenvalues, with multiplicities, of a Hermitian matrix: from an
eigenbasis, and for similar matrices. Also a comparison of the traces `∑ e^(-β λ_i)` of two
matrices whose quadratic forms differ by little (from Peierls' inequality). Pure mathematics; no
physical assumption is used.

## Main results
- `sum_eigenvalues_eq_of_basis`
- `sum_eigenvalues_eq_of_mul_eq`
- `sum_exp_eigenvalues_le`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix Finset Polynomial
open scoped ComplexOrder

variable {m κ : Type*} [Fintype m] [DecidableEq m] [Fintype κ] [DecidableEq κ]
variable {A B : Matrix m m ℂ}

omit [DecidableEq κ] in
private theorem sum_eigenvalues_eq_of_charpoly (hA : A.IsHermitian) {l : κ → ℝ}
    (h : A.charpoly = ∏ k, (X - C (l k : ℂ))) (f : ℝ → ℝ) :
    ∑ i, f (hA.eigenvalues i) = ∑ k, f (l k) := by
  have h1 := hA.roots_charpoly_eq_eigenvalues
  have h2 : A.charpoly.roots = (univ.val.map l).map ((↑) : ℝ → ℂ) := by
    rw [h, roots_prod _ _ (prod_ne_zero_iff.mpr fun k _ => X_sub_C_ne_zero _)]
    simp only [roots_X_sub_C, Multiset.bind_singleton, Multiset.map_map, Function.comp_def]
  have h3 : univ.val.map hA.eigenvalues = univ.val.map l := by
    refine Multiset.map_injective Complex.ofReal_injective ?_
    rw [← h2, h1, Multiset.map_map]
    rfl
  have h4 := congrArg (fun s : Multiset ℝ => (s.map f).sum) h3
  simpa only [Multiset.map_map, Function.comp_def, sum_eq_multiset_sum] using h4

omit [DecidableEq κ] in
/-- A basis of eigenvectors with real eigenvalues lists the eigenvalues with their
multiplicities. -/
theorem sum_eigenvalues_eq_of_basis (hA : A.IsHermitian) (b : Module.Basis κ ℂ (m → ℂ))
    (l : κ → ℝ) (h : ∀ k, A *ᵥ b k = (l k : ℂ) • b k) (f : ℝ → ℝ) :
    ∑ i, f (hA.eigenvalues i) = ∑ k, f (l k) := by
  classical
  refine sum_eigenvalues_eq_of_charpoly hA ?_ f
  have h1 : LinearMap.toMatrix b b A.mulVecLin = diagonal fun k => (l k : ℂ) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.mulVecLin_apply, h, map_smul, b.repr_self, smul_apply,
      smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      rw [Finsupp.single_eq_same, mul_one, diagonal_apply_eq]
    · rw [Finsupp.single_eq_of_ne hij, mul_zero, diagonal_apply_ne _ hij]
  rw [← Matrix.charpoly_mulVecLin, ← LinearMap.charpoly_toMatrix A.mulVecLin b, h1,
    charpoly_diagonal]

/-- Similar Hermitian matrices have the same eigenvalues with the same multiplicities. -/
theorem sum_eigenvalues_eq_of_mul_eq (hA : A.IsHermitian) (hB : B.IsHermitian)
    (W : (Matrix m m ℂ)ˣ) (h : A * W.val = W.val * B) (f : ℝ → ℝ) :
    ∑ i, f (hA.eigenvalues i) = ∑ i, f (hB.eigenvalues i) := by
  refine sum_eigenvalues_eq_of_charpoly hA ?_ f
  have h1 : A = W.val * B * (W⁻¹).val := by
    rw [← h, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [h1, coe_units_inv, charpoly_units_conj, hB.charpoly_eq]
  rfl

/-- Renaming the basis of a Hermitian matrix does not change sums over its eigenvalues. -/
theorem sum_eigenvalues_eq_of_submatrix {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (e : n ≃ m)
    (h : A.submatrix e e = B) (f : ℝ → ℝ) :
    ∑ i, f (hA.eigenvalues i) = ∑ i, f (hB.eigenvalues i) := by
  have h1 : (A.submatrix e e).charpoly = A.charpoly := charpoly_reindex e.symm A
  have h2 : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C ((hB.eigenvalues i : ℝ) : ℂ)) := by
    rw [← h1, h, hB.charpoly_eq]
    rfl
  have h3 : univ.val.map hA.eigenvalues = univ.val.map hB.eigenvalues := by
    have h4 := hA.roots_charpoly_eq_eigenvalues
    rw [h2, Polynomial.roots_prod _ _ (prod_ne_zero_iff.2 fun i _ => Polynomial.X_sub_C_ne_zero _)]
      at h4
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at h4
    refine Multiset.map_injective Complex.ofReal_injective ?_
    rw [Multiset.map_map, Multiset.map_map]
    exact h4.symm
  have h5 := congrArg (fun s : Multiset ℝ => (s.map f).sum) h3
  simpa only [Multiset.map_map, Function.comp_def, sum_eq_multiset_sum] using h5

/-- **Comparison of partition sums**: if `⟨v, A v⟩ ≤ ⟨v, B v⟩ + c ⟨v, v⟩` for all `v`, then
`tr e^(-β B) ≤ e^(β c) tr e^(-β A)` for `β ≥ 0`. -/
theorem sum_exp_eigenvalues_le (hA : A.IsHermitian) (hB : B.IsHermitian) {β c : ℝ} (hβ : 0 ≤ β)
    (h : ∀ v : m → ℂ, (star v ⬝ᵥ (A *ᵥ v)).re
      ≤ (star v ⬝ᵥ (B *ᵥ v)).re + c * (star v ⬝ᵥ v).re) :
    ∑ i, Real.exp (-β * hB.eigenvalues i)
      ≤ Real.exp (β * c) * ∑ i, Real.exp (-β * hA.eigenvalues i) := by
  set ψ := hA.eigenvectorBasis with hψ
  set φ := hB.eigenvectorBasis with hφ
  set p : m → m → ℝ := fun i k => ‖inner ℂ (ψ k) (φ i)‖ ^ 2 with hp
  have hnorm : ∀ (u : OrthonormalBasis m ℂ (EuclideanSpace ℂ m)) (i : m),
      star (u i).ofLp ⬝ᵥ (u i).ofLp = 1 := by
    intro u i
    have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (u i)
    rw [u.orthonormal.norm_eq_one, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
    simpa using h1
  have hrow : ∀ i, ∑ k, p i k = 1 := fun i => by
    rw [hp, ψ.sum_sq_norm_inner_right, φ.orthonormal.norm_eq_one, one_pow]
  have hcol : ∀ k, ∑ i, p i k = 1 := fun k => by
    rw [hp, φ.sum_sq_norm_inner_left, ψ.orthonormal.norm_eq_one, one_pow]
  -- the expectation of `A` in an eigenvector of `B` is an average of the eigenvalues of `A`
  have hexp : ∀ i, (star (φ i).ofLp ⬝ᵥ (A *ᵥ (φ i).ofLp)).re
      = ∑ k, p i k * hA.eigenvalues k := by
    intro i
    have hsum : (φ i).ofLp = ∑ k, inner ℂ (ψ k) (φ i) • (ψ k).ofLp := by
      conv_lhs => rw [← ψ.sum_repr' (φ i)]
      rw [WithLp.ofLp_sum]
      rfl
    have hAv : A *ᵥ (φ i).ofLp
        = ∑ k, ((hA.eigenvalues k : ℂ) * inner ℂ (ψ k) (φ i)) • (ψ k).ofLp := by
      conv_lhs => rw [hsum]
      rw [mulVec_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [mulVec_smul, hψ, hA.mulVec_eigenvectorBasis, ← Complex.coe_smul, smul_smul, mul_comm]
    have h2 : ∀ k, star (φ i).ofLp ⬝ᵥ (ψ k).ofLp = starRingEnd ℂ (inner ℂ (ψ k) (φ i)) := by
      intro k
      rw [inner_conj_symm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [hAv, dotProduct_sum, Complex.re_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [dotProduct_smul, h2, smul_eq_mul, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
  have hBφ : ∀ i, (star (φ i).ofLp ⬝ᵥ (B *ᵥ (φ i).ofLp)).re = hB.eigenvalues i := by
    intro i
    rw [hφ, hB.mulVec_eigenvectorBasis, ← Complex.coe_smul, dotProduct_smul, hnorm, smul_eq_mul,
      mul_one, Complex.ofReal_re]
  have hi : ∀ i, Real.exp (-β * hB.eigenvalues i)
      ≤ Real.exp (β * c) * ∑ k, p i k * Real.exp (-β * hA.eigenvalues k) := by
    intro i
    have h1 := h (φ i).ofLp
    rw [hexp, hBφ, hnorm, Complex.one_re, mul_one] at h1
    have h2 := convexOn_exp.map_sum_le (t := univ) (w := p i)
      (p := fun k => -β * hA.eigenvalues k) (fun k _ => sq_nonneg _) (hrow i)
      (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at h2
    have h3 : ∑ k, p i k * (-β * hA.eigenvalues k) = -β * ∑ k, p i k * hA.eigenvalues k := by
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by ring
    rw [h3] at h2
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
    rw [← Real.exp_add, Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left h1 hβ
    linear_combination this
  refine (sum_le_sum fun i _ => hi i).trans_eq ?_
  rw [← mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_mul, hcol, one_mul]

section Norm

open scoped Matrix.Norms.L2Operator

/-- The mean value of a matrix in a vector is bounded by its norm. -/
theorem abs_re_star_dotProduct_mulVec_le_norm {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℂ) (x : m → ℂ) : |(star x ⬝ᵥ (M *ᵥ x)).re| ≤ ‖M‖ * (star x ⬝ᵥ x).re := by
  set y := WithLp.toLp 2 x with hy
  have h1 : star x ⬝ᵥ (M *ᵥ x) = inner ℂ y (toEuclideanCLM (𝕜 := ℂ) M y) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  have h2 : (star x ⬝ᵥ x).re = ‖y‖ ^ 2 := by
    rw [@norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  rw [h1, h2, sq, ← mul_assoc, l2_opNorm_toEuclideanCLM M |>.symm]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((toEuclideanCLM (𝕜 := ℂ) M).le_opNorm y) (norm_nonneg _)

end Norm

end PhysicsMath.Mathematics
