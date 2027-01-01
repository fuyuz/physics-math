module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Partial derivatives

The partial derivatives of functions on `Fin d → ℝ` and the few facts about them that the field
theories use. Pure analysis; no physical assumption is used.

## Main definitions
- `partialDeriv i f`: `∂_i f = ∂f/∂x_i`

## Main results
- `partialDeriv_comm`, `partialDeriv_comm_of_contDiffAt`: partial derivatives of a `C²` function
  commute
- `fderiv_apply_eq_sum`: a derivative in terms of the partial derivatives
- `partialDeriv_comp_smul`: the derivative of a rescaled function
- `partialDeriv_clm_comp`: partial derivatives commute with continuous linear maps
- `partialDeriv_matrix_mulVec`: partial derivatives commute with constant real matrices
- `partialDeriv_comp_cons`, `hasDerivAt_comp_cons_zero`: derivatives of slices
- `dotProduct_partialDeriv_eq_zero_of_const`, `dotProduct_deriv_eq_zero`: the derivative of a field
  of vectors of constant length is orthogonal to it
- `partialDeriv_eq_of_eq_on_hyperplane`: derivatives along a hyperplane only need the values on it
-/

@[expose] public section

open scoped ContDiff

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {d : ℕ} {f g : (Fin d → ℝ) → E} {x : Fin d → ℝ} {i : Fin d} {n : ℕ∞ω}

/-- The partial derivative `∂_i f = ∂f/∂x_i` at the point `x`. -/
noncomputable def partialDeriv (i : Fin d) (f : (Fin d → ℝ) → E) (x : Fin d → ℝ) : E :=
  fderiv ℝ f x (Pi.single i 1)

theorem contDiff_partialDeriv (hf : ContDiff ℝ (n + 1) f) : ContDiff ℝ n (partialDeriv i f) :=
  (hf.fderiv_right le_rfl).clm_apply contDiff_const

theorem continuous_partialDeriv (hf : ContDiff ℝ 1 f) : Continuous (partialDeriv i f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem hasCompactSupport_partialDeriv (hf : HasCompactSupport f) :
    HasCompactSupport (partialDeriv i f) :=
  hf.fderiv_apply ℝ _

@[simp]
theorem partialDeriv_const (i : Fin d) (c : E) (x : Fin d → ℝ) :
    partialDeriv i (fun _ => c) x = 0 := by
  simp [partialDeriv]

theorem partialDeriv_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y => f y + g y) x = partialDeriv i f x + partialDeriv i g x := by
  simp only [partialDeriv, fderiv_fun_add hf hg, _root_.add_apply]

theorem partialDeriv_sub (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y => f y - g y) x = partialDeriv i f x - partialDeriv i g x := by
  simp only [partialDeriv, fderiv_fun_sub hf hg, _root_.sub_apply]

/-- The partial derivative of a rescaled function; no differentiability is needed. -/
theorem partialDeriv_comp_smul (c : ℝ) (i : Fin d) (f : (Fin d → ℝ) → E) (x : Fin d → ℝ) :
    partialDeriv i (fun y => f (c • y)) x = c • partialDeriv i f (c • x) := by
  rw [partialDeriv, fderiv_comp_smul, _root_.smul_apply, partialDeriv]

/-- Functions that agree on the hyperplane `y j = 0` have the same derivatives along it. -/
theorem partialDeriv_eq_of_eq_on_hyperplane {j : Fin d} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (h : ∀ y : Fin d → ℝ, y j = 0 → f y = g y) (hx : x j = 0)
    (hi : i ≠ j) : partialDeriv i f x = partialDeriv i g x := by
  have hline : ∀ {f : (Fin d → ℝ) → E}, DifferentiableAt ℝ f x →
      HasDerivAt (fun s : ℝ => f (x + s • Pi.single i 1)) (partialDeriv i f x) 0 := by
    intro f hf
    exact hf.hasFDerivAt.hasLineDerivAt (Pi.single i 1)
  have heq : (fun s : ℝ => f (x + s • Pi.single i 1)) = fun s => g (x + s • Pi.single i 1) := by
    funext s
    refine h _ ?_
    simp [hx, hi.symm]
  exact (heq ▸ hline hf).unique (hline hg)

/-- Partial derivatives commute with continuous linear maps. -/
theorem partialDeriv_clm_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    (hf : DifferentiableAt ℝ f x) (i : Fin d) :
    partialDeriv i (fun y => L (f y)) x = L (partialDeriv i f x) := by
  have h : fderiv ℝ (fun y => L (f y)) x = L.comp (fderiv ℝ f x) :=
    (L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  simp only [partialDeriv, h, ContinuousLinearMap.comp_apply]

/-- `∂_i (M f) = M ∂_i f` for a constant real matrix `M`. -/
theorem partialDeriv_matrix_mulVec {m k : Type*} [Fintype m] [Fintype k] (M : Matrix m k ℝ)
    {f : (Fin d → ℝ) → k → ℝ} (hf : DifferentiableAt ℝ f x) (i : Fin d) :
    partialDeriv i (fun y => M.mulVec (f y)) x = M.mulVec (partialDeriv i f x) := by
  classical
  exact partialDeriv_clm_comp (LinearMap.toContinuousLinearMap M.mulVecLin) hf i

/-- The derivative of a curve of vectors with constant `v · v` is orthogonal to the vector. -/
theorem dotProduct_deriv_eq_zero {k : Type*} [Fintype k] {v : ℝ → k → ℝ} {v' : k → ℝ} {t c : ℝ}
    (hv : HasDerivAt v v' t) (hc : ∀ s, v s ⬝ᵥ v s = c) : v t ⬝ᵥ v' = 0 := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (hasDerivAt_pi.1 hv j).fun_mul (hasDerivAt_pi.1 hv j)
  have e : (fun s => ∑ j, v s j * v s j) = fun _ => c := funext hc
  rw [e] at h
  have h2 := h.unique (hasDerivAt_const t c)
  simp only [mul_comm (v' _), Finset.sum_add_distrib] at h2
  rw [dotProduct]
  linarith

/-- The partial derivatives of a field with constant `f · f` are orthogonal to the field. -/
theorem dotProduct_partialDeriv_eq_zero_of_const {k : Type*} [Fintype k]
    {f : (Fin d → ℝ) → k → ℝ} {c : ℝ}
    (hf : DifferentiableAt ℝ f x) (hc : ∀ y, f y ⬝ᵥ f y = c) (i : Fin d) :
    f x ⬝ᵥ partialDeriv i f x = 0 := by
  have hd : HasDerivAt (fun s : ℝ => f (x + s • Pi.single i 1)) (partialDeriv i f x) 0 :=
    hf.hasFDerivAt.hasLineDerivAt (Pi.single i 1)
  simpa using dotProduct_deriv_eq_zero hd fun _ => hc _

theorem partialDeriv_neg :
    partialDeriv i (fun y => -f y) x = -partialDeriv i f x := by
  simp only [partialDeriv, fderiv_fun_neg, _root_.neg_apply]

theorem partialDeriv_const_mul {f : (Fin d → ℝ) → ℝ} (c : ℝ) (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (fun y => c * f y) x = c * partialDeriv i f x := by
  simp only [partialDeriv, fderiv_const_mul hf, _root_.smul_apply, smul_eq_mul]

theorem partialDeriv_div_const {f : (Fin d → ℝ) → ℝ} (hf : DifferentiableAt ℝ f x) (c : ℝ)
    (i : Fin d) : partialDeriv i (fun y => f y / c) x = partialDeriv i f x / c := by
  simp only [div_eq_inv_mul]
  exact partialDeriv_const_mul _ hf

theorem partialDeriv_const_smul (c : ℝ) (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (fun y => c • f y) x = c • partialDeriv i f x := by
  simp only [partialDeriv, fderiv_fun_const_smul hf, _root_.smul_apply]

theorem partialDeriv_sum {ι : Type*} {s : Finset ι} {f : ι → (Fin d → ℝ) → E}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) :
    partialDeriv i (fun y => ∑ k ∈ s, f k y) x = ∑ k ∈ s, partialDeriv i (f k) x := by
  simp only [partialDeriv, fderiv_fun_sum hf, _root_.sum_apply]

/-- The derivative of `f` in the direction `w` is `∑ κ, w_κ ∂_κ f`. -/
theorem fderiv_apply_eq_sum (f : (Fin d → ℝ) → E) (x w : Fin d → ℝ) :
    fderiv ℝ f x w = ∑ κ, w κ • partialDeriv κ f x := by
  conv_lhs => rw [← Finset.univ_sum_single w]
  rw [map_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  have h : (Pi.single κ (w κ) : Fin d → ℝ) = w κ • Pi.single κ 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [h, map_smul, partialDeriv]

theorem differentiableAt_partialDeriv_of_contDiffAt (hf : ContDiffAt ℝ 2 f x) (i : Fin d) :
    DifferentiableAt ℝ (partialDeriv i f) x :=
  ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const _)

/-- Partial derivatives commute at a point near which the function is `C²`. -/
theorem partialDeriv_comm_of_contDiffAt (hf : ContDiffAt ℝ 2 f x) (i j : Fin d) :
    partialDeriv i (partialDeriv j f) x = partialDeriv j (partialDeriv i f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h : ∀ α β : Fin d, partialDeriv α (partialDeriv β f) x
      = fderiv ℝ (fderiv ℝ f) x (Pi.single α 1) (Pi.single β 1) := by
    intro α β
    have : partialDeriv β f = fun y => fderiv ℝ f y (Pi.single β 1) := rfl
    rw [partialDeriv, this, fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h, h]
  exact hf.isSymmSndFDerivAt (by simp) _ _

/-- Partial derivatives of a twice continuously differentiable function commute:
`∂_i ∂_j f = ∂_j ∂_i f`. -/
theorem partialDeriv_comm (hf : ContDiff ℝ 2 f) (i j : Fin d) (x : Fin d → ℝ) :
    partialDeriv i (partialDeriv j f) x = partialDeriv j (partialDeriv i f) x :=
  partialDeriv_comm_of_contDiffAt hf.contDiffAt i j

/-- Third partial derivatives of a `C³` function can be permuted cyclically. -/
theorem partialDeriv_rotate {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ 3 g) (α β γ : Fin d)
    (x : Fin d → ℝ) :
    partialDeriv α (partialDeriv β (partialDeriv γ g)) x
      = partialDeriv β (partialDeriv γ (partialDeriv α g)) x := by
  have h : partialDeriv α (partialDeriv γ g) = partialDeriv γ (partialDeriv α g) :=
    funext fun y => partialDeriv_comm (hg.of_le (by norm_num)) α γ y
  rw [partialDeriv_comm (contDiff_partialDeriv (n := 2) hg), h]

/-- `∂_α ∂_α` commutes with finite sums of `C²` functions. -/
theorem partialDeriv_partialDeriv_sum {ι : Type*} [Fintype ι] {g : ι → (Fin d → ℝ) → ℝ}
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (α : Fin d) (x : Fin d → ℝ) :
    partialDeriv α (partialDeriv α fun y => ∑ j, g j y) x
      = ∑ j, partialDeriv α (partialDeriv α (g j)) x := by
  have h : (partialDeriv α fun y => ∑ j, g j y) = fun y => ∑ j, partialDeriv α (g j) y :=
    funext fun y => partialDeriv_sum fun j _ => (hg j).differentiable two_ne_zero y
  rw [h, partialDeriv_sum fun j _ =>
    (contDiff_partialDeriv (n := 1) (hg j)).differentiable one_ne_zero x]

/-- `∂_α ∂_α` commutes with differences of `C²` functions. -/
theorem partialDeriv_partialDeriv_sub {f g : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (α : Fin d) (x : Fin d → ℝ) :
    partialDeriv α (partialDeriv α fun y => f y - g y) x
      = partialDeriv α (partialDeriv α f) x - partialDeriv α (partialDeriv α g) x := by
  have h : (partialDeriv α fun y => f y - g y)
      = fun y => partialDeriv α f y - partialDeriv α g y :=
    funext fun y => partialDeriv_sub (hf.differentiable two_ne_zero y)
      (hg.differentiable two_ne_zero y)
  rw [h, partialDeriv_sub
    ((contDiff_partialDeriv (n := 1) hf).differentiable one_ne_zero x)
    ((contDiff_partialDeriv (n := 1) hg).differentiable one_ne_zero x)]

/-- A partial derivative of the slice `w ↦ F (t, w)` is a partial derivative of `F`. -/
theorem partialDeriv_comp_cons {F : (Fin (d + 1) → ℝ) → E} {t : ℝ} {z : Fin d → ℝ}
    (hF : DifferentiableAt ℝ F (Fin.cons t z)) (j : Fin d) :
    partialDeriv j (fun w : Fin d → ℝ => F (Fin.cons t w)) z
      = partialDeriv j.succ F (Fin.cons t z) := by
  set L : (Fin d → ℝ) →L[ℝ] (Fin (d + 1) → ℝ) := ContinuousLinearMap.pi
    (Fin.cons (α := fun _ => (Fin d → ℝ) →L[ℝ] ℝ) 0 fun i => ContinuousLinearMap.proj i) with hL
  have h : HasFDerivAt (fun w : Fin d → ℝ => (Fin.cons t w : Fin (d + 1) → ℝ)) L z := by
    refine hasFDerivAt_pi.2 fun μ => Fin.cases ?_ (fun i => ?_) μ
    · simpa only [Fin.cons_zero] using hasFDerivAt_const t z
    · simpa only [Fin.cons_succ, ContinuousLinearMap.proj] using
        hasFDerivAt_apply (𝕜 := ℝ) i z
  have hc := hF.hasFDerivAt.comp z h
  rw [partialDeriv, partialDeriv, show (fun w : Fin d → ℝ => F (Fin.cons t w))
    = F ∘ fun w => Fin.cons t w from rfl, hc.fderiv, ContinuousLinearMap.comp_apply]
  congr 1
  funext μ
  refine Fin.cases ?_ (fun i => ?_) μ
  · simp [hL, (Fin.succ_ne_zero j).symm]
  · simp [hL, Pi.single_apply]

/-- The derivative of `s ↦ F (s, y)` in the first coordinate is `∂_0 F`. -/
theorem hasDerivAt_comp_cons_zero {F : (Fin (d + 1) → ℝ) → E} {t : ℝ} {z : Fin d → ℝ}
    (hF : DifferentiableAt ℝ F (Fin.cons t z)) :
    HasDerivAt (fun s : ℝ => F (Fin.cons s z)) (partialDeriv 0 F (Fin.cons t z)) t := by
  have h : HasDerivAt (fun s : ℝ => (Fin.cons s z : Fin (d + 1) → ℝ)) (Pi.single 0 1) t := by
    refine hasDerivAt_pi.2 fun μ => Fin.cases ?_ (fun i => ?_) μ
    · simpa using hasDerivAt_id' t
    · simpa [Fin.succ_ne_zero] using hasDerivAt_const t (z i)
  exact hF.hasFDerivAt.comp_hasDerivAt t h

end PhysicsMath.Mathematics
