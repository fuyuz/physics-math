module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Derivatives of curves of matrices, entry by entry

A curve of matrices with real or complex entries is differentiated entry by entry, so that no norm
of matrices has to be chosen. The rules for products, adjoints and traces, and Jacobi's formula
`(det M)' = tr(adj M · M')`, which also holds where `M` is not invertible. Pure analysis; no
physical assumption is used.

## Main definitions
- `HasDerivAtEntries M M' t`

## Main results
- `HasDerivAtEntries.mul`, `HasDerivAtEntries.conjTranspose`, `HasDerivAtEntries.trace`,
  `HasDerivAtEntries.trace_pow`
- `HasDerivAtEntries.det`: Jacobi's formula
- `eq_of_hasDerivAtEntries_zero`
-/

@[expose] public section

open Matrix

namespace PhysicsMath.Mathematics

variable {𝕜 : Type*} [RCLike 𝕜] {l m n : Type*}

/-- `M'` is the derivative of the curve of matrices `M` at `t`, entry by entry. -/
def HasDerivAtEntries (M : ℝ → Matrix m n 𝕜) (M' : Matrix m n 𝕜) (t : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun s => M s i j) (M' i j) t

namespace HasDerivAtEntries

variable {M N : ℝ → Matrix m n 𝕜} {M' N' : Matrix m n 𝕜} {t : ℝ}

theorem const (A : Matrix m n 𝕜) : HasDerivAtEntries (fun _ => A) 0 t :=
  fun _ _ => hasDerivAt_const _ _

theorem add (hM : HasDerivAtEntries M M' t) (hN : HasDerivAtEntries N N' t) :
    HasDerivAtEntries (fun s => M s + N s) (M' + N') t := fun i j => (hM i j).add (hN i j)

theorem sub (hM : HasDerivAtEntries M M' t) (hN : HasDerivAtEntries N N' t) :
    HasDerivAtEntries (fun s => M s - N s) (M' - N') t := fun i j => (hM i j).sub (hN i j)

theorem const_smul (hM : HasDerivAtEntries M M' t) (c : 𝕜) :
    HasDerivAtEntries (fun s => c • M s) (c • M') t := fun i j => (hM i j).const_mul c

theorem unique (h₁ : HasDerivAtEntries M M' t) (h₂ : HasDerivAtEntries M N' t) : M' = N' :=
  Matrix.ext fun i j => (h₁ i j).unique (h₂ i j)

theorem congr_deriv (h : HasDerivAtEntries M M' t) (e : M' = N') : HasDerivAtEntries M N' t :=
  e ▸ h

theorem mul [Fintype m] {M : ℝ → Matrix l m 𝕜} {M' : Matrix l m 𝕜} {N : ℝ → Matrix m n 𝕜}
    {N' : Matrix m n 𝕜} (hM : HasDerivAtEntries M M' t) (hN : HasDerivAtEntries N N' t) :
    HasDerivAtEntries (fun s => M s * N s) (M' * N t + M t * N') t := fun i j => by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hM i k).mul (hN k j)
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact h

theorem conjTranspose (hM : HasDerivAtEntries M M' t) :
    HasDerivAtEntries (fun s => (M s)ᴴ) M'ᴴ t := fun i j => (hM j i).star

theorem trace [Fintype m] {M : ℝ → Matrix m m 𝕜} {M' : Matrix m m 𝕜}
    (hM : HasDerivAtEntries M M' t) : HasDerivAt (fun s => (M s).trace) M'.trace t :=
  HasDerivAt.fun_sum fun i _ => hM i i

/-- `(tr Mⁿ)' = n tr(Mⁿ⁻¹ M')`. -/
theorem trace_pow [Fintype m] [DecidableEq m] {M : ℝ → Matrix m m 𝕜} {M' : Matrix m m 𝕜}
    (hM : HasDerivAtEntries M M' t) (n : ℕ) :
    HasDerivAt (fun s => (M s ^ n).trace) (n * (M t ^ (n - 1) * M').trace) t := by
  -- a form that can be proved by induction
  have key : ∀ n : ℕ, ∃ D, HasDerivAtEntries (fun s => M s ^ n) D t ∧
      ∀ k, (M t ^ k * D).trace = n * (M t ^ (k + n - 1) * M').trace := by
    intro n
    induction n with
    | zero =>
      refine ⟨0, ?_, fun k => by simp⟩
      simp only [pow_zero]
      exact const 1
    | succ n ih =>
      obtain ⟨D, hD, htr⟩ := ih
      refine ⟨D * M t + M t ^ n * M', ?_, fun k => ?_⟩
      · simp only [pow_succ]
        exact hD.mul hM
      have cyc : (M t ^ k * (D * M t)).trace = (M t ^ (k + 1) * D).trace := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_succ']
      rw [Matrix.mul_add, Matrix.trace_add, cyc, htr, ← Matrix.mul_assoc, ← pow_add,
        show k + 1 + n - 1 = k + n by omega, show k + (n + 1) - 1 = k + n by omega]
      push_cast
      ring
  obtain ⟨D, hD, htr⟩ := key n
  have h := htr 0
  rw [pow_zero, Matrix.one_mul, zero_add] at h
  exact h ▸ hD.trace

/-- **Jacobi's formula** `(det M)' = tr(adj M · M')`. -/
theorem det [Fintype m] [DecidableEq m] {M : ℝ → Matrix m m 𝕜} {M' : Matrix m m 𝕜}
    (hM : HasDerivAtEntries M M' t) :
    HasDerivAt (fun s => (M s).det) ((M t).adjugate * M').trace t := by
  have h : HasDerivAt (fun s => ∑ σ : Equiv.Perm m,
      ((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ i, M s (σ i) i)
      (∑ σ : Equiv.Perm m, ((Equiv.Perm.sign σ : ℤ) : 𝕜)
        * ∑ i, (∏ j ∈ Finset.univ.erase i, M t (σ j) j) • M' (σ i) i) t :=
    HasDerivAt.fun_sum fun σ _ =>
      (HasDerivAt.fun_finsetProd fun i _ => hM (σ i) i).const_mul _
  have hfun : (fun s => (M s).det)
      = fun s => ∑ σ : Equiv.Perm m, ((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ i, M s (σ i) i :=
    funext fun s => det_apply' _
  rw [hfun]
  refine h.congr_deriv ?_
  -- the derivative is the sum of the determinants with one column differentiated
  have hcol : ∀ i, ((M t).updateCol i fun k => M' k i).det = ((M t).adjugate * M') i i := by
    intro i
    rw [← cramer_apply, cramer_eq_adjugate_mulVec]
    rfl
  have hprod : ∀ (σ : Equiv.Perm m) (i : m),
      ∏ j, (M t).updateCol i (fun k => M' k i) (σ j) j
        = (∏ j ∈ Finset.univ.erase i, M t (σ j) j) * M' (σ i) i := by
    intro σ i
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), updateCol_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [updateCol_ne (Finset.ne_of_mem_erase hj)]
  simp only [Matrix.trace, diag_apply, ← hcol]
  simp only [det_apply', hprod, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

end HasDerivAtEntries

/-- A curve of matrices whose derivative vanishes is constant. -/
theorem eq_of_hasDerivAtEntries_zero {M : ℝ → Matrix m n 𝕜}
    (h : ∀ t, HasDerivAtEntries M 0 t) (s t : ℝ) : M s = M t :=
  Matrix.ext fun i j => is_const_of_deriv_eq_zero (f := fun s => M s i j)
    (fun t => (h t i j).differentiableAt) (fun t => (h t i j).deriv) s t

end PhysicsMath.Mathematics
