module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Partial derivatives

The partial derivatives of functions on `Fin d → ℝ` and the few facts about them that the field
theories use. Pure analysis; no physical assumption is used.

## Main definitions
- `partialDeriv i f`: `∂_i f = ∂f/∂x_i`

## Main results
- `partialDeriv_comm`: partial derivatives of a `C²` function commute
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

theorem partialDeriv_neg :
    partialDeriv i (fun y => -f y) x = -partialDeriv i f x := by
  simp only [partialDeriv, fderiv_fun_neg, _root_.neg_apply]

theorem partialDeriv_const_mul {f : (Fin d → ℝ) → ℝ} (c : ℝ) (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (fun y => c * f y) x = c * partialDeriv i f x := by
  simp only [partialDeriv, fderiv_const_mul hf, _root_.smul_apply, smul_eq_mul]

theorem partialDeriv_sum {ι : Type*} {s : Finset ι} {f : ι → (Fin d → ℝ) → E}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) :
    partialDeriv i (fun y => ∑ k ∈ s, f k y) x = ∑ k ∈ s, partialDeriv i (f k) x := by
  simp only [partialDeriv, fderiv_fun_sum hf, _root_.sum_apply]

/-- Partial derivatives of a twice continuously differentiable function commute:
`∂_i ∂_j f = ∂_j ∂_i f`. -/
theorem partialDeriv_comm (hf : ContDiff ℝ 2 f) (i j : Fin d) (x : Fin d → ℝ) :
    partialDeriv i (partialDeriv j f) x = partialDeriv j (partialDeriv i f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) x
  have h : ∀ α β : Fin d, partialDeriv α (partialDeriv β f) x
      = fderiv ℝ (fderiv ℝ f) x (Pi.single α 1) (Pi.single β 1) := by
    intro α β
    have : partialDeriv β f = fun y => fderiv ℝ f y (Pi.single β 1) := rfl
    rw [partialDeriv, this, fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h, h]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) _ _

end PhysicsMath.Mathematics
