module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import PhysicsMath.SpaceTime.Minkowski.Basic

/-!
# Partial derivatives on spacetime

The partial derivative `∂_μ` and the few facts about it used for electromagnetism. This file is
pure analysis; no physical assumption is used.

## Main definitions
- `partialDeriv μ f`: `∂_μ f = ∂f/∂x^μ`

## Main results
- `partialDeriv_comm`: partial derivatives of a `C²` function commute

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §6
-/

@[expose] public section

open PhysicsMath.SpaceTime.Minkowski
open scoped ContDiff

namespace PhysicsMath.Electromagnetism.Maxwell

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : FourVector → E} {x : FourVector} {μ ν : Fin 4} {n : ℕ∞ω}

/-- The partial derivative `∂_μ f = ∂f/∂x^μ` at the event `x`. -/
noncomputable def partialDeriv (μ : Fin 4) (f : FourVector → E) (x : FourVector) : E :=
  fderiv ℝ f x (Pi.single μ 1)

theorem contDiff_partialDeriv (hf : ContDiff ℝ (n + 1) f) : ContDiff ℝ n (partialDeriv μ f) :=
  (hf.fderiv_right le_rfl).clm_apply contDiff_const

theorem continuous_partialDeriv (hf : ContDiff ℝ 1 f) : Continuous (partialDeriv μ f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem hasCompactSupport_partialDeriv (hf : HasCompactSupport f) :
    HasCompactSupport (partialDeriv μ f) :=
  hf.fderiv_apply ℝ _

@[simp]
theorem partialDeriv_const (μ : Fin 4) (c : E) (x : FourVector) :
    partialDeriv μ (fun _ => c) x = 0 := by
  simp [partialDeriv]

theorem partialDeriv_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv μ (fun y => f y + g y) x = partialDeriv μ f x + partialDeriv μ g x := by
  simp only [partialDeriv, fderiv_fun_add hf hg, _root_.add_apply]

theorem partialDeriv_sub (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv μ (fun y => f y - g y) x = partialDeriv μ f x - partialDeriv μ g x := by
  simp only [partialDeriv, fderiv_fun_sub hf hg, _root_.sub_apply]

theorem partialDeriv_neg :
    partialDeriv μ (fun y => -f y) x = -partialDeriv μ f x := by
  simp only [partialDeriv, fderiv_fun_neg, _root_.neg_apply]

theorem partialDeriv_const_mul {f : FourVector → ℝ} (c : ℝ) (hf : DifferentiableAt ℝ f x) :
    partialDeriv μ (fun y => c * f y) x = c * partialDeriv μ f x := by
  simp only [partialDeriv, fderiv_const_mul hf, _root_.smul_apply, smul_eq_mul]

theorem partialDeriv_sum {ι : Type*} {s : Finset ι} {f : ι → FourVector → E}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    partialDeriv μ (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, partialDeriv μ (f i) x := by
  simp only [partialDeriv, fderiv_fun_sum hf, _root_.sum_apply]

/-- Partial derivatives of a twice continuously differentiable function commute:
`∂_μ ∂_ν f = ∂_ν ∂_μ f`. -/
theorem partialDeriv_comm (hf : ContDiff ℝ 2 f) (μ ν : Fin 4) (x : FourVector) :
    partialDeriv μ (partialDeriv ν f) x = partialDeriv ν (partialDeriv μ f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) x
  have h : ∀ α β : Fin 4, partialDeriv α (partialDeriv β f) x
      = fderiv ℝ (fderiv ℝ f) x (Pi.single α 1) (Pi.single β 1) := by
    intro α β
    have : partialDeriv β f = fun y => fderiv ℝ f y (Pi.single β 1) := rfl
    rw [partialDeriv, this, fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h, h]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) _ _

end PhysicsMath.Electromagnetism.Maxwell
