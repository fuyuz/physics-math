module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt

/-!
# The sum of the absolute values of the eigenvalues

For a Hermitian matrix `A` and an orthonormal basis `φ_k`,

`∑ |λ| ≤ ∑_k ‖A φ_k‖`,

with equality if the `φ_k` are eigenvectors of `A²`. This bounds the trace of `|A|` without
matrix functions. Pure mathematics; no physical assumption is used.

## Main results
- `sum_abs_eigenvalues_le`
- `sum_abs_eigenvalues_eq`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix Finset

variable {m κ : Type*} [Fintype m] [DecidableEq m] [Fintype κ] {A : Matrix m m ℂ}

/-- The weight `|⟨e_i, φ_k⟩|²` of the eigenvector `e_i` of `A` in the vector `φ_k`. -/
private noncomputable def weight (hA : A.IsHermitian)
    (φ : OrthonormalBasis κ ℂ (EuclideanSpace ℂ m)) (i : m) (k : κ) : ℝ :=
  ‖inner ℂ (hA.eigenvectorBasis i) (φ k)‖ ^ 2

private theorem sum_weight_left (hA : A.IsHermitian)
    (φ : OrthonormalBasis κ ℂ (EuclideanSpace ℂ m)) (k : κ) : ∑ i, weight hA φ i k = 1 := by
  simp only [weight]
  rw [hA.eigenvectorBasis.sum_sq_norm_inner_right, φ.orthonormal.norm_eq_one, one_pow]

private theorem sum_weight_right (hA : A.IsHermitian)
    (φ : OrthonormalBasis κ ℂ (EuclideanSpace ℂ m)) (i : m) : ∑ k, weight hA φ i k = 1 := by
  simp only [weight]
  rw [φ.sum_sq_norm_inner_left, hA.eigenvectorBasis.orthonormal.norm_eq_one, one_pow]

private theorem toEuclideanLin_eigenvectorBasis (hA : A.IsHermitian) (i : m) :
    toEuclideanLin A (hA.eigenvectorBasis i)
      = (hA.eigenvalues i : ℂ) • hA.eigenvectorBasis i := by
  refine WithLp.ofLp_injective 2 ?_
  rw [ofLp_toLpLin, WithLp.ofLp_smul, hA.mulVec_eigenvectorBasis, Complex.coe_smul]

private theorem inner_eigenvectorBasis_apply (hA : A.IsHermitian) (i : m)
    (v : EuclideanSpace ℂ m) :
    inner ℂ (hA.eigenvectorBasis i) (toEuclideanLin A v)
      = (hA.eigenvalues i : ℂ) * inner ℂ (hA.eigenvectorBasis i) v := by
  rw [← isSymmetric_toEuclideanLin_iff.2 hA (hA.eigenvectorBasis i) v,
    toEuclideanLin_eigenvectorBasis, inner_smul_left, Complex.conj_ofReal]

private theorem norm_sq_apply (hA : A.IsHermitian)
    (φ : OrthonormalBasis κ ℂ (EuclideanSpace ℂ m)) (k : κ) :
    ‖toEuclideanLin A (φ k)‖ ^ 2 = ∑ i, weight hA φ i k * hA.eigenvalues i ^ 2 := by
  rw [← hA.eigenvectorBasis.sum_sq_norm_inner_right]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_eigenvectorBasis_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, mul_comm, weight]

private theorem sum_abs_eigenvalues_eq_sum (hA : A.IsHermitian)
    (φ : OrthonormalBasis κ ℂ (EuclideanSpace ℂ m)) :
    ∑ i, |hA.eigenvalues i| = ∑ k, ∑ i, weight hA φ i k * |hA.eigenvalues i| := by
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_mul, sum_weight_right, one_mul]

/-- **`∑ |λ| ≤ ∑_k ‖A φ_k‖`** for every orthonormal basis `φ`. -/
theorem sum_abs_eigenvalues_le (hA : A.IsHermitian)
    (φ : OrthonormalBasis κ ℂ (EuclideanSpace ℂ m)) :
    ∑ i, |hA.eigenvalues i| ≤ ∑ k, ‖toEuclideanLin A (φ k)‖ := by
  rw [sum_abs_eigenvalues_eq_sum hA φ]
  refine sum_le_sum fun k _ => ?_
  have hw : ∀ i, 0 ≤ weight hA φ i k := fun i => sq_nonneg _
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (r := fun i => weight hA φ i k * |hA.eigenvalues i|) (f := fun i => weight hA φ i k)
    (g := fun i => weight hA φ i k * hA.eigenvalues i ^ 2) (fun i _ => hw i)
    (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
    (fun i _ => le_of_eq (by rw [mul_pow, sq_abs]; ring))
  rw [sum_weight_left, one_mul, ← norm_sq_apply] at h
  exact (sq_le_sq₀ (sum_nonneg fun i _ => mul_nonneg (hw i) (abs_nonneg _))
    (norm_nonneg _)).1 h

/-- **Equality** holds if the `φ_k` are eigenvectors of `A²`. -/
theorem sum_abs_eigenvalues_eq (hA : A.IsHermitian)
    (φ : OrthonormalBasis κ ℂ (EuclideanSpace ℂ m)) (μ : κ → ℝ)
    (h : ∀ k, toEuclideanLin A (toEuclideanLin A (φ k)) = (μ k : ℂ) • φ k) :
    ∑ i, |hA.eigenvalues i| = ∑ k, ‖toEuclideanLin A (φ k)‖ := by
  rw [sum_abs_eigenvalues_eq_sum hA φ]
  refine sum_congr rfl fun k _ => ?_
  -- only eigenvalues with `λ² = μ_k` have a weight
  have key : ∀ i, weight hA φ i k * hA.eigenvalues i ^ 2 = weight hA φ i k * μ k := by
    intro i
    have h1 := congrArg (fun v => inner ℂ (hA.eigenvectorBasis i) v) (h k)
    simp only [inner_eigenvectorBasis_apply, inner_smul_right] at h1
    rcases eq_or_ne (inner ℂ (hA.eigenvectorBasis i) (φ k)) 0 with h0 | h0
    · simp [weight, h0]
    · have h2 : (hA.eigenvalues i : ℂ) ^ 2 = (μ k : ℂ) := by
        refine mul_right_cancel₀ h0 ?_
        rw [sq, mul_assoc]
        exact h1
      rw [← Complex.ofReal_pow, Complex.ofReal_inj] at h2
      rw [h2]
  have hn : ‖toEuclideanLin A (φ k)‖ ^ 2 = μ k := by
    rw [norm_sq_apply hA φ, sum_congr rfl fun i _ => key i, ← sum_mul, sum_weight_left, one_mul]
  have habs : ∀ i, weight hA φ i k * |hA.eigenvalues i|
      = weight hA φ i k * ‖toEuclideanLin A (φ k)‖ := by
    intro i
    rcases eq_or_ne (weight hA φ i k) 0 with h0 | h0
    · rw [h0, zero_mul, zero_mul]
    · have h1 : hA.eigenvalues i ^ 2 = ‖toEuclideanLin A (φ k)‖ ^ 2 := by
        rw [hn]
        exact mul_left_cancel₀ h0 (key i)
      rw [(sq_eq_sq_iff_abs_eq_abs _ _).1 h1, abs_norm]
  rw [sum_congr rfl fun i _ => habs i, ← sum_mul, sum_weight_left, one_mul]

end PhysicsMath.Mathematics
