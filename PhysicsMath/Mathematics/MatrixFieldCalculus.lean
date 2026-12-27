module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Calculus of complex matrix fields on the plane

Matrix fields `M : X → Matrix m n ℂ` are smooth if their entries are, and on the plane they are
differentiated entry by entry. Pure analysis; no
physical assumption is used.

## Main definitions
- `SmoothMatrixAt N M k`: every entry of `M` is `C^N` at `k`
- `matrixDeriv e M`: the derivative of `M` in the direction `e`

## Main results
- `matrixDeriv_mul`: the product rule
- `matrixDeriv_comm`: derivatives in two directions of a `C²` field commute
- `SmoothMatrixAt.inv`: the inverse of a smooth invertible matrix field is smooth
-/

@[expose] public section

open Matrix Filter
open scoped ContDiff Topology ComplexConjugate

namespace PhysicsMath.Mathematics

variable {m n o : Type*} {N : ℕ∞ω}

section Smooth

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {M M' : X → Matrix m n ℂ} {k : X}

/-- Every entry of the matrix field `M` is `C^N` at `k`. -/
def SmoothMatrixAt (N : ℕ∞ω) (M : X → Matrix m n ℂ) (k : X) : Prop :=
  ∀ i j, ContDiffAt ℝ N (fun x => M x i j) k

theorem SmoothMatrixAt.of_le {N' : ℕ∞ω} (h : SmoothMatrixAt N M k) (hN : N' ≤ N) :
    SmoothMatrixAt N' M k := fun i j => (h i j).of_le hN

theorem SmoothMatrixAt.differentiableAt (h : SmoothMatrixAt N M k) (hN : N ≠ 0) (i : m) (j : n) :
    DifferentiableAt ℝ (fun x => M x i j) k := (h i j).differentiableAt hN

theorem SmoothMatrixAt.continuousAt (h : SmoothMatrixAt N M k) (i : m) (j : n) :
    ContinuousAt (fun x => M x i j) k := (h i j).continuousAt

theorem smoothMatrixAt_const (A : Matrix m n ℂ) : SmoothMatrixAt N (fun _ => A) k :=
  fun _ _ => contDiffAt_const

theorem SmoothMatrixAt.add (h : SmoothMatrixAt N M k) (h' : SmoothMatrixAt N M' k) :
    SmoothMatrixAt N (fun x => M x + M' x) k := fun i j => (h i j).add (h' i j)

theorem SmoothMatrixAt.sub (h : SmoothMatrixAt N M k) (h' : SmoothMatrixAt N M' k) :
    SmoothMatrixAt N (fun x => M x - M' x) k := fun i j => (h i j).sub (h' i j)

theorem SmoothMatrixAt.mul [Fintype n] {M' : X → Matrix n o ℂ} (h : SmoothMatrixAt N M k)
    (h' : SmoothMatrixAt N M' k) : SmoothMatrixAt N (fun x => M x * M' x) k := fun i j => by
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun l _ => (h i l).mul (h' l j)

theorem SmoothMatrixAt.conjTranspose (h : SmoothMatrixAt N M k) :
    SmoothMatrixAt N (fun x => (M x)ᴴ) k := fun i j =>
  Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp k (h j i)

theorem SmoothMatrixAt.trace [Fintype n] {M : X → Matrix n n ℂ} (h : SmoothMatrixAt N M k) :
    ContDiffAt ℝ N (fun x => (M x).trace) k := by
  simp only [Matrix.trace, Matrix.diag_apply]
  exact ContDiffAt.sum fun i _ => h i i

theorem SmoothMatrixAt.det [Fintype n] [DecidableEq n] {M : X → Matrix n n ℂ}
    (h : SmoothMatrixAt N M k) : ContDiffAt ℝ N (fun x => (M x).det) k := by
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => h (σ i) i)

theorem SmoothMatrixAt.adjugate [Fintype n] [DecidableEq n] {M : X → Matrix n n ℂ}
    (h : SmoothMatrixAt N M k) : SmoothMatrixAt N (fun x => (M x).adjugate) k := fun i j => by
  simp only [Matrix.adjugate_apply]
  refine SmoothMatrixAt.det (M := fun x => (M x).updateRow j (Pi.single i 1)) fun a b => ?_
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact contDiffAt_const
  · exact h a b

/-- The inverse of a smooth matrix field is smooth where the determinant does not vanish. -/
theorem SmoothMatrixAt.inv [Fintype n] [DecidableEq n] {M : X → Matrix n n ℂ}
    (h : SmoothMatrixAt N M k) (h0 : (M k).det ≠ 0) : SmoothMatrixAt N (fun x => (M x)⁻¹) k :=
  fun i j => by
    simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    exact (h.det.inv h0).mul (h.adjugate i j)

end Smooth

variable {M M' : ℝ × ℝ → Matrix m n ℂ} {k e f : ℝ × ℝ}

/-- The derivative of the matrix field `M` in the direction `e`, taken entry by entry. -/
noncomputable def matrixDeriv (e : ℝ × ℝ) (M : ℝ × ℝ → Matrix m n ℂ) (k : ℝ × ℝ) : Matrix m n ℂ :=
  Matrix.of fun i j => fderiv ℝ (fun x => M x i j) k e

theorem matrixDeriv_apply (i : m) (j : n) :
    matrixDeriv e M k i j = fderiv ℝ (fun x => M x i j) k e := rfl

theorem SmoothMatrixAt.matrixDeriv (h : SmoothMatrixAt (N + 1) M k) :
    SmoothMatrixAt N (matrixDeriv e M) k := fun i j =>
  ((h i j).fderiv_right le_rfl).clm_apply contDiffAt_const

theorem matrixDeriv_congr (h : M =ᶠ[𝓝 k] M') : matrixDeriv e M k = matrixDeriv e M' k := by
  ext i j
  have : (fun x => M x i j) =ᶠ[𝓝 k] fun x => M' x i j := h.mono fun x hx => by simp only [hx]
  rw [matrixDeriv_apply, matrixDeriv_apply, this.fderiv_eq]

@[simp]
theorem matrixDeriv_const (A : Matrix m n ℂ) : matrixDeriv e (fun _ => A) k = 0 := by
  ext i j
  simp [matrixDeriv_apply]

/-- **The product rule** for matrix fields. -/
theorem matrixDeriv_mul [Fintype n] {M' : ℝ × ℝ → Matrix n o ℂ}
    (h : ∀ i j, DifferentiableAt ℝ (fun x => M x i j) k)
    (h' : ∀ i j, DifferentiableAt ℝ (fun x => M' x i j) k) :
    matrixDeriv e (fun x => M x * M' x) k
      = matrixDeriv e M k * M' k + M k * matrixDeriv e M' k := by
  ext i j
  simp only [matrixDeriv_apply, Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  have hs : HasFDerivAt (fun x => ∑ l, M x i l * M' x l j)
      (∑ l, (M k i l • fderiv ℝ (fun x => M' x l j) k
        + M' k l j • fderiv ℝ (fun x => M x i l) k)) k :=
    HasFDerivAt.fun_sum fun l _ => (h i l).hasFDerivAt.mul (h' l j).hasFDerivAt
  rw [hs.fderiv, _root_.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- The derivative of the trace is the trace of the derivative. -/
theorem fderiv_trace [Fintype n] {M : ℝ × ℝ → Matrix n n ℂ}
    (h : ∀ i j, DifferentiableAt ℝ (fun x => M x i j) k) :
    fderiv ℝ (fun x => (M x).trace) k e = (matrixDeriv e M k).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, matrixDeriv_apply]
  rw [fderiv_fun_sum fun i _ => h i i, _root_.sum_apply]

/-- Derivatives of a twice continuously differentiable matrix field commute. -/
theorem matrixDeriv_comm (h : SmoothMatrixAt 2 M k) :
    matrixDeriv e (matrixDeriv f M) k = matrixDeriv f (matrixDeriv e M) k := by
  ext i j
  have hs : IsSymmSndFDerivAt ℝ (fun x => M x i j) k := (h i j).isSymmSndFDerivAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ (fun x => M x i j)) k :=
    ((h i j).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have key : ∀ a b : ℝ × ℝ, fderiv ℝ (fun x => fderiv ℝ (fun y => M y i j) x b) k a
      = fderiv ℝ (fderiv ℝ (fun y => M y i j)) k a b := by
    intro a b
    rw [fderiv_clm_apply hd (differentiableAt_const b)]
    simp
  change fderiv ℝ (fun x => fderiv ℝ (fun y => M y i j) x f) k e
    = fderiv ℝ (fun x => fderiv ℝ (fun y => M y i j) x e) k f
  rw [key, key, hs]

/-- The matrix derivative gives the derivative of each entry along a line. -/
theorem hasDerivAt_apply_line {t : ℝ} {i : m} {j : n}
    (h : DifferentiableAt ℝ (fun x => M x i j) (k + t • e)) :
    HasDerivAt (fun s : ℝ => M (k + s • e) i j) (matrixDeriv e M (k + t • e) i j) t := by
  have hl : HasDerivAt (fun s : ℝ => k + s • e) e t := by
    simpa using ((hasDerivAt_id t).smul_const e).const_add k
  exact h.hasFDerivAt.comp_hasDerivAt t hl

/-- The entries of the derivative of a `C¹` matrix field are continuous. -/
theorem SmoothMatrixAt.continuousAt_matrixDeriv (h : SmoothMatrixAt 1 M k) (i : m) (j : n) :
    ContinuousAt (fun x => PhysicsMath.Mathematics.matrixDeriv e M x i j) k :=
  (SmoothMatrixAt.matrixDeriv (N := 0) (by simpa using h) i j).continuousAt

end PhysicsMath.Mathematics
