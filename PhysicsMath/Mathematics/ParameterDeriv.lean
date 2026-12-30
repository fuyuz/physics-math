module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import PhysicsMath.Mathematics.PartialDeriv

/-!
# Derivatives in a parameter and in the variables commute

For `F(s, x)` twice continuously differentiable, `∂ₛ ∂ᵢ F = ∂ᵢ ∂ₛ F`. Pure analysis; no physical
assumption is used.

## Main results
- `hasDerivAt_partialDeriv_param`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

variable {d : ℕ}

/-- The derivative in the parameter `s` of `∂ᵢ F(s, ·)` is `∂ᵢ` of the derivative in `s`. -/
theorem hasDerivAt_partialDeriv_param {F : ℝ × (Fin d → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (i : Fin d) (x : Fin d → ℝ) (s : ℝ) :
    HasDerivAt (fun s => partialDeriv i (fun y => F (s, y)) x)
      (partialDeriv i (fun y => deriv (fun r => F (r, y)) s) x) s := by
  have dF : Differentiable ℝ F := hF.differentiable two_ne_zero
  have ddF : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (m := 1) one_add_one_eq_two.le).differentiable one_ne_zero
  have inner : ∀ (r : ℝ) (y : Fin d → ℝ), partialDeriv i (fun y => F (r, y)) y
      = fderiv ℝ F (r, y) (0, Pi.single i 1) := by
    intro r y
    have h : HasFDerivAt (fun y => F (r, y)) ((fderiv ℝ F (r, y)).comp
        (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ))) y :=
      (dF (r, y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right r y)
    unfold partialDeriv
    rw [h.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  have param : ∀ (r : ℝ) (y : Fin d → ℝ), deriv (fun r => F (r, y)) r
      = fderiv ℝ F (r, y) (1, 0) := by
    intro r y
    have h : HasDerivAt (fun r => F (r, y)) (fderiv ℝ F (r, y) (1, 0)) r :=
      (dF (r, y)).hasFDerivAt.comp_hasDerivAt r
        ((hasDerivAt_id' r).prodMk (hasDerivAt_const r y))
    exact h.deriv
  simp only [inner, param]
  have left : HasDerivAt (fun s => fderiv ℝ F (s, x) (0, Pi.single i 1))
      (fderiv ℝ (fderiv ℝ F) (s, x) (1, 0) (0, Pi.single i 1)) s := by
    have h := (ddF (s, x)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))
    exact ((ContinuousLinearMap.apply ℝ ℝ ((0, Pi.single i 1) : ℝ × (Fin d → ℝ))
      ).hasFDerivAt.comp_hasDerivAt s h)
  have right : partialDeriv i (fun y => fderiv ℝ F (s, y) (1, 0)) x
      = fderiv ℝ (fderiv ℝ F) (s, x) (0, Pi.single i 1) (1, 0) := by
    have h := (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × (Fin d → ℝ))).hasFDerivAt.comp x
      ((ddF (s, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right s x))
    unfold partialDeriv
    exact congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ => L (Pi.single i 1)) h.fderiv
  rw [right]
  exact left.congr_deriv
    ((hF.contDiffAt.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, Pi.single i 1))

end PhysicsMath.Mathematics
