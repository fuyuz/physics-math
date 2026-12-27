module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import PhysicsMath.Mathematics.ProductRule

/-!
# Calculus of fields that are smooth at a point

Partial derivatives of functions that are only smooth near a point, and of vector-valued and
matrix-valued functions, entry by entry. Pure analysis; no physical assumption is used.

## Main definitions
- `vecDeriv i V`: `∂_i V^a`
- `matrixDeriv i M`: `∂_i M_ab`
- `SmoothVecAt V x`, `SmoothMatrixAt M x`: every entry is smooth at `x`

## Main results
- `partialDeriv_comm_of_contDiffAt`: partial derivatives commute
- `fderiv_apply_eq_sum`: a derivative in terms of the partial derivatives
- `partialDeriv_comp`: the chain rule
- `matrixDeriv_mul`, `vecDeriv_mulVec`: the product rules
- `SmoothMatrixAt.inv`: the inverse of a smooth invertible matrix field is smooth
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter

namespace PhysicsMath.Mathematics.PseudoRiemannian

variable {d p q r : ℕ} {x : Fin d → ℝ} {i j : Fin d}

/-! ### Scalar functions -/

/-- A partial derivative only depends on the function near the point. -/
theorem partialDeriv_congr {f g : (Fin d → ℝ) → ℝ} (h : f =ᶠ[𝓝 x] g) :
    partialDeriv i f x = partialDeriv i g x := by
  rw [partialDeriv, partialDeriv, h.fderiv_eq]

/-- A function smooth at `x` is differentiable at `x`. -/
theorem differentiableAt_of_smooth {f : (Fin d → ℝ) → ℝ} (hf : ContDiffAt ℝ ∞ f x) :
    DifferentiableAt ℝ f x :=
  hf.differentiableAt (by simp)

/-- The partial derivatives of a function smooth at `x` are smooth at `x`. -/
theorem contDiffAt_partialDeriv {f : (Fin d → ℝ) → ℝ} (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (partialDeriv i f) x :=
  (hf.fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const

/-- Partial derivatives commute at a point where the function is smooth. -/
theorem partialDeriv_comm_of_contDiffAt {f : (Fin d → ℝ) → ℝ} (hf : ContDiffAt ℝ ∞ f x)
    (i j : Fin d) :
    partialDeriv i (partialDeriv j f) x = partialDeriv j (partialDeriv i f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)
  have h : ∀ α β : Fin d, partialDeriv α (partialDeriv β f) x
      = fderiv ℝ (fderiv ℝ f) x (Pi.single α 1) (Pi.single β 1) := by
    intro α β
    have : partialDeriv β f = fun y => fderiv ℝ f y (Pi.single β 1) := rfl
    rw [partialDeriv, this, fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h, h]
  have h2 : ContDiffAt ℝ 2 f x := hf.of_le (WithTop.coe_le_coe.2 le_top)
  exact h2.isSymmSndFDerivAt (by simp) _ _

/-- A derivative is the sum of the partial derivatives times the components. -/
theorem fderiv_apply_eq_sum (f : (Fin d → ℝ) → ℝ) (y e : Fin d → ℝ) :
    fderiv ℝ f y e = ∑ c, e c * partialDeriv c f y := by
  conv_lhs => rw [pi_eq_sum_univ' e]
  rw [map_sum]
  exact Finset.sum_congr rfl fun c _ => by rw [map_smul, smul_eq_mul, partialDeriv]

/-- **Chain rule**: `∂_i (f ∘ φ) = ∑_e (∂_i φ^e) (∂_e f) ∘ φ`. -/
theorem partialDeriv_comp {f : (Fin p → ℝ) → ℝ} {φ : (Fin d → ℝ) → (Fin p → ℝ)}
    (hf : DifferentiableAt ℝ f (φ x)) (hφ : DifferentiableAt ℝ φ x) :
    partialDeriv i (fun y => f (φ y)) x
      = ∑ e, partialDeriv i (fun y => φ y e) x * partialDeriv e f (φ x) := by
  have hcomp : fderiv ℝ (fun y => f (φ y)) x = (fderiv ℝ f (φ x)).comp (fderiv ℝ φ x) :=
    fderiv_comp x hf hφ
  have hentry : ∀ e, partialDeriv i (fun y => φ y e) x = fderiv ℝ φ x (Pi.single i 1) e := by
    intro e
    rw [partialDeriv, show (fun y => φ y e) = fun y => (fun z => z e) (φ y) from rfl]
    have h := (hasFDerivAt_apply (𝕜 := ℝ) e (φ x)).comp x hφ.hasFDerivAt
    rw [show (fun y => (fun z : Fin p → ℝ => z e) (φ y)) = (fun f : Fin p → ℝ => f e) ∘ φ
      from rfl, h.fderiv]
    rfl
  simp only [hentry]
  rw [partialDeriv, hcomp, ContinuousLinearMap.comp_apply]
  conv_lhs => rw [pi_eq_sum_univ' (fderiv ℝ φ x (Pi.single i 1))]
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_smul, smul_eq_mul, partialDeriv]

/-! ### Vector and matrix fields -/

/-- `∂_i V^a`, the partial derivative of a vector field, entry by entry. -/
noncomputable def vecDeriv (i : Fin d) (V : (Fin d → ℝ) → Fin p → ℝ) (x : Fin d → ℝ) :
    Fin p → ℝ :=
  fun a => partialDeriv i (fun y => V y a) x

/-- `∂_i M_ab`, the partial derivative of a matrix field, entry by entry. -/
noncomputable def matrixDeriv (i : Fin d) (M : (Fin d → ℝ) → Matrix (Fin p) (Fin q) ℝ)
    (x : Fin d → ℝ) : Matrix (Fin p) (Fin q) ℝ :=
  Matrix.of fun a b => partialDeriv i (fun y => M y a b) x

/-- Every entry of the vector field is smooth at `x`. -/
def SmoothVecAt (V : (Fin d → ℝ) → Fin p → ℝ) (x : Fin d → ℝ) : Prop :=
  ∀ a, ContDiffAt ℝ ∞ (fun y => V y a) x

/-- Every entry of the matrix field is smooth at `x`. -/
def SmoothMatrixAt (M : (Fin d → ℝ) → Matrix (Fin p) (Fin q) ℝ) (x : Fin d → ℝ) : Prop :=
  ∀ a b, ContDiffAt ℝ ∞ (fun y => M y a b) x

@[simp]
theorem vecDeriv_apply (i : Fin d) (V : (Fin d → ℝ) → Fin p → ℝ) (x : Fin d → ℝ) (a : Fin p) :
    vecDeriv i V x a = partialDeriv i (fun y => V y a) x := rfl

@[simp]
theorem matrixDeriv_apply (i : Fin d) (M : (Fin d → ℝ) → Matrix (Fin p) (Fin q) ℝ)
    (x : Fin d → ℝ) (a : Fin p) (b : Fin q) :
    matrixDeriv i M x a b = partialDeriv i (fun y => M y a b) x := rfl

variable {V W : (Fin d → ℝ) → Fin p → ℝ}
variable {M M' : (Fin d → ℝ) → Matrix (Fin p) (Fin q) ℝ}
variable {N : (Fin d → ℝ) → Matrix (Fin q) (Fin r) ℝ}

theorem vecDeriv_congr (h : V =ᶠ[𝓝 x] W) : vecDeriv i V x = vecDeriv i W x :=
  funext fun a => partialDeriv_congr (h.fun_comp fun v => v a)

theorem matrixDeriv_congr (h : M =ᶠ[𝓝 x] M') : matrixDeriv i M x = matrixDeriv i M' x := by
  ext a b
  exact partialDeriv_congr (h.fun_comp fun m => m a b)

@[simp]
theorem matrixDeriv_const (i : Fin d) (A : Matrix (Fin p) (Fin q) ℝ) (x : Fin d → ℝ) :
    matrixDeriv i (fun _ => A) x = 0 := by
  ext a b; simp

@[simp]
theorem vecDeriv_const (i : Fin d) (v : Fin p → ℝ) (x : Fin d → ℝ) :
    vecDeriv i (fun _ => v) x = 0 := by
  ext a; simp

theorem SmoothMatrixAt.const (A : Matrix (Fin p) (Fin q) ℝ) :
    SmoothMatrixAt (fun _ => A) x := fun _ _ => contDiffAt_const

theorem SmoothVecAt.const (v : Fin p → ℝ) : SmoothVecAt (fun _ => v) x :=
  fun _ => contDiffAt_const

theorem SmoothMatrixAt.add (hM : SmoothMatrixAt M x) (hM' : SmoothMatrixAt M' x) :
    SmoothMatrixAt (fun y => M y + M' y) x := fun a b => (hM a b).add (hM' a b)

theorem SmoothMatrixAt.sub (hM : SmoothMatrixAt M x) (hM' : SmoothMatrixAt M' x) :
    SmoothMatrixAt (fun y => M y - M' y) x := fun a b => (hM a b).sub (hM' a b)

theorem SmoothMatrixAt.transpose (hM : SmoothMatrixAt M x) :
    SmoothMatrixAt (fun y => (M y)ᵀ) x := fun a b => hM b a

theorem SmoothMatrixAt.mul (hM : SmoothMatrixAt M x) (hN : SmoothMatrixAt N x) :
    SmoothMatrixAt (fun y => M y * N y) x := fun a b => by
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun k _ => (hM a k).mul (hN k b)

theorem SmoothMatrixAt.mulVec (hM : SmoothMatrixAt M x) {V : (Fin d → ℝ) → Fin q → ℝ}
    (hV : SmoothVecAt V x) : SmoothVecAt (fun y => M y *ᵥ V y) x := fun a => by
  simp only [Matrix.mulVec, dotProduct]
  exact ContDiffAt.sum fun k _ => (hM a k).mul (hV k)

theorem SmoothMatrixAt.matrixDeriv (hM : SmoothMatrixAt M x) :
    SmoothMatrixAt (matrixDeriv i M) x := fun a b => contDiffAt_partialDeriv (hM a b)

theorem SmoothVecAt.vecDeriv (hV : SmoothVecAt V x) : SmoothVecAt (vecDeriv i V) x :=
  fun a => contDiffAt_partialDeriv (hV a)

theorem matrixDeriv_add (hM : SmoothMatrixAt M x) (hM' : SmoothMatrixAt M' x) :
    matrixDeriv i (fun y => M y + M' y) x = matrixDeriv i M x + matrixDeriv i M' x := by
  ext a b
  exact partialDeriv_add (differentiableAt_of_smooth (hM a b))
    (differentiableAt_of_smooth (hM' a b))

theorem matrixDeriv_sub (hM : SmoothMatrixAt M x) (hM' : SmoothMatrixAt M' x) :
    matrixDeriv i (fun y => M y - M' y) x = matrixDeriv i M x - matrixDeriv i M' x := by
  ext a b
  exact partialDeriv_sub (differentiableAt_of_smooth (hM a b))
    (differentiableAt_of_smooth (hM' a b))

theorem matrixDeriv_transpose :
    matrixDeriv i (fun y => (M y)ᵀ) x = (matrixDeriv i M x)ᵀ := rfl

/-- **Product rule** for matrix fields: `∂(M N) = (∂M) N + M ∂N`. -/
theorem matrixDeriv_mul (hM : SmoothMatrixAt M x) (hN : SmoothMatrixAt N x) :
    matrixDeriv i (fun y => M y * N y) x
      = matrixDeriv i M x * N x + M x * matrixDeriv i N x := by
  ext a b
  have hM' := fun k => differentiableAt_of_smooth (hM a k)
  have hN' := fun k => differentiableAt_of_smooth (hN k b)
  simp only [matrixDeriv_apply, Matrix.mul_apply, Matrix.add_apply]
  rw [partialDeriv_sum (f := fun k y => M y a k * N y k b) fun k _ => (hM' k).mul (hN' k),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => partialDeriv_mul (hM' k) (hN' k)

/-- **Product rule** for a matrix applied to a vector: `∂(M V) = (∂M) V + M ∂V`. -/
theorem vecDeriv_mulVec {V : (Fin d → ℝ) → Fin q → ℝ} (hM : SmoothMatrixAt M x)
    (hV : SmoothVecAt V x) :
    vecDeriv i (fun y => M y *ᵥ V y) x
      = matrixDeriv i M x *ᵥ V x + M x *ᵥ vecDeriv i V x := by
  ext a
  have hM' := fun k => differentiableAt_of_smooth (hM a k)
  have hV' := fun k => differentiableAt_of_smooth (hV k)
  simp only [vecDeriv_apply, Matrix.mulVec, dotProduct, Pi.add_apply, matrixDeriv_apply]
  rw [partialDeriv_sum (f := fun k y => M y a k * V y k) fun k _ => (hM' k).mul (hV' k),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => partialDeriv_mul (hM' k) (hV' k)

/-- Partial derivatives of a smooth matrix field commute. -/
theorem matrixDeriv_comm (hM : SmoothMatrixAt M x) (i j : Fin d) :
    matrixDeriv i (matrixDeriv j M) x = matrixDeriv j (matrixDeriv i M) x := by
  ext a b
  exact partialDeriv_comm_of_contDiffAt (hM a b) i j

/-! ### Determinant and inverse -/

theorem contDiffAt_det {M : (Fin d → ℝ) → Matrix (Fin p) (Fin p) ℝ} (hM : SmoothMatrixAt M x) :
    ContDiffAt ℝ ∞ (fun y => (M y).det) x := by
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ =>
    contDiffAt_const.mul (contDiffAt_prod fun k _ => hM (σ k) k)

/-- The inverse of a smooth matrix field is smooth where the determinant does not vanish. -/
theorem SmoothMatrixAt.inv {M : (Fin d → ℝ) → Matrix (Fin p) (Fin p) ℝ}
    (hM : SmoothMatrixAt M x) (h : (M x).det ≠ 0) : SmoothMatrixAt (fun y => (M y)⁻¹) x := by
  intro a b
  simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  refine ((contDiffAt_det hM).inv h).mul ?_
  simp only [Matrix.adjugate_apply]
  refine contDiffAt_det fun k l => ?_
  simp only [Matrix.updateRow_apply]
  by_cases hk : k = b
  · simp only [hk, ite_true]; exact contDiffAt_const
  · simp only [hk, ite_false]; exact hM k l

end PhysicsMath.Mathematics.PseudoRiemannian
