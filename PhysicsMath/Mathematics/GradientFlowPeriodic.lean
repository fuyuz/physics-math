module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Gradient flows have no periodic orbits

For `x' = -M(x) ∇F(x)` with a positive operator `M(x)`, the function `F` does not increase along a
solution, and every periodic solution is constant. Pure analysis; no physical assumption is used.

## Main results
- `antitone_comp_of_gradientFlow`
- `eq_of_periodic_gradientFlow`

The operator `M` must be symmetric (it is part of `ContinuousLinearMap.IsPositive`): with an
antisymmetric `M` one has `⟪y, M y⟫ = 0`, and Hamiltonian systems have periodic orbits.
-/

@[expose] public section

open Function
open scoped InnerProductSpace Gradient

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- A positive operator whose quadratic form vanishes at `y` annihilates `y`. -/
theorem apply_eq_zero_of_isPositive {M : E →L[ℝ] E} (hM : M.IsPositive) {y : E}
    (h : ⟪y, M y⟫_ℝ = 0) : M y = 0 := by
  have hsym : ⟪y, M (M y)⟫_ℝ = ⟪M y, M y⟫_ℝ := (hM.isSymmetric y (M y)).symm
  have hq : ∀ s : ℝ, 0 ≤ 2 * s * ‖M y‖ ^ 2 + s ^ 2 * ⟪M y, M (M y)⟫_ℝ := by
    intro s
    have h0 := hM.inner_nonneg_right (y + s • M y)
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, h, hsym, real_inner_self_eq_norm_sq] at h0
    linear_combination h0
  have hc := hM.inner_nonneg_right (M y)
  set c := ⟪M y, M (M y)⟫_ℝ
  have h1 := hq (-(‖M y‖ ^ 2) / (c + 1))
  have hc1 : (0 : ℝ) < c + 1 := by linarith
  have h2 : 2 * (-(‖M y‖ ^ 2) / (c + 1)) * ‖M y‖ ^ 2 + (-(‖M y‖ ^ 2) / (c + 1)) ^ 2 * c
      = -(‖M y‖ ^ 4 * (c + 2) / (c + 1) ^ 2) := by
    field_simp
    ring
  rw [h2, neg_nonneg] at h1
  have h3 : ‖M y‖ ^ 4 ≤ 0 := by
    have h4 := (div_le_iff₀ (pow_pos hc1 2)).1 h1
    rw [zero_mul] at h4
    exact nonpos_of_mul_nonpos_left h4 (by linarith)
  have h5 : ‖M y‖ ^ 4 = 0 := le_antisymm h3 (by positivity)
  exact norm_eq_zero.1 (eq_zero_of_pow_eq_zero h5)

variable {F : E → ℝ} {M : E → E →L[ℝ] E} {x : ℝ → E}

private theorem hasDerivAt_comp_gradientFlow (hF : Differentiable ℝ F)
    (hx : ∀ t, HasDerivAt x (-(M (x t) (∇ F (x t)))) t) (t : ℝ) :
    HasDerivAt (fun s => F (x s)) (-⟪∇ F (x t), M (x t) (∇ F (x t))⟫_ℝ) t := by
  have h := (hF (x t)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t (hx t)
  rwa [InnerProductSpace.toDual_apply_apply, inner_neg_right] at h

/-- Along `x' = -M ∇F` with positive `M`, the function `F` does not increase. -/
theorem antitone_comp_of_gradientFlow (hF : Differentiable ℝ F) (hM : ∀ y, (M y).IsPositive)
    (hx : ∀ t, HasDerivAt x (-(M (x t) (∇ F (x t)))) t) : Antitone fun s => F (x s) :=
  antitone_of_hasDerivAt_nonpos (hasDerivAt_comp_gradientFlow hF hx) fun t =>
    neg_nonpos.2 ((hM (x t)).inner_nonneg_right _)

/-- **No periodic orbits**: a periodic solution of `x' = -M(x) ∇F(x)` with positive `M` is
constant. -/
theorem eq_of_periodic_gradientFlow (hF : Differentiable ℝ F) (hM : ∀ y, (M y).IsPositive)
    (hx : ∀ t, HasDerivAt x (-(M (x t) (∇ F (x t)))) t) {T : ℝ} (hT : 0 < T)
    (hper : Periodic x T) (s t : ℝ) : x s = x t := by
  have hanti := antitone_comp_of_gradientFlow hF hM hx
  have hgper : Periodic (fun s => F (x s)) T := fun s => congrArg F (hper s)
  have hconst : ∀ a b, F (x a) = F (x b) := by
    have key : ∀ a b, a ≤ b → F (x a) ≤ F (x b) := by
      intro a b _
      obtain ⟨n, hn⟩ := Archimedean.arch (b - a) hT
      rw [nsmul_eq_mul] at hn
      have hp : F (x (a + n * T)) = F (x a) := hgper.nat_mul n a
      rw [← hp]
      exact hanti (by linarith)
    intro a b
    rcases le_total a b with h | h
    · exact le_antisymm (key a b h) (hanti h)
    · exact le_antisymm (hanti h) (key b a h)
  have hzero : ∀ r, HasDerivAt x 0 r := by
    intro r
    have h1 : HasDerivAt (fun s => F (x s)) 0 r := by
      have : (fun s => F (x s)) = fun _ => F (x r) := funext fun s => hconst s r
      rw [this]
      exact hasDerivAt_const _ _
    have h2 := (hasDerivAt_comp_gradientFlow hF hx r).unique h1
    rw [neg_eq_zero] at h2
    have h3 := hx r
    rwa [apply_eq_zero_of_isPositive (hM (x r)) h2, neg_zero] at h3
  exact is_const_of_deriv_eq_zero (fun r => (hzero r).differentiableAt)
    (fun r => (hzero r).deriv) s t

end PhysicsMath.Mathematics
