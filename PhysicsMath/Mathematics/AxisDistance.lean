module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import PhysicsMath.Mathematics.PartialDeriv

/-!
# Functions of the distance from an axis

`s = x² + y²` on `ℝ³`, and the partial derivatives of functions of `s` and of `z`. Pure analysis; no
physical assumption is used.

## Main definitions
- `radSq x`

## Main results
- `partialDeriv_comp_radSq`, `partialDeriv_profile`
-/

@[expose] public section

open Matrix
open scoped ContDiff

namespace PhysicsMath.Mathematics

variable {f : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {x : Fin 3 → ℝ} {n : ℕ∞ω}

/-- The square `x² + y²` of the distance from the `z` axis. -/
def radSq (x : Fin 3 → ℝ) : ℝ := x 0 ^ 2 + x 1 ^ 2

theorem radSq_nonneg (x : Fin 3 → ℝ) : 0 ≤ radSq x := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem contDiff_radSq : ContDiff ℝ n radSq :=
  ((contDiff_pi.1 contDiff_id 0).pow 2).add ((contDiff_pi.1 contDiff_id 1).pow 2)

/-- The derivative of a function of the distance from the axis. -/
theorem partialDeriv_comp_radSq (hf : DifferentiableAt ℝ f (radSq x)) (i : Fin 3) :
    partialDeriv i (fun y => f (radSq y)) x
      = deriv f (radSq x) * ![2 * x 0, 2 * x 1, 0] i := by
  have h0 := (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) x).pow 2
  have h1 := (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) x).pow 2
  have h := hf.hasDerivAt.comp_hasFDerivAt x (h0.add h1)
  have e : fderiv ℝ (fun y => f (radSq y)) x = _ := h.fderiv
  rw [partialDeriv, e]
  fin_cases i <;> simp

theorem partialDeriv_coordinate (i j : Fin 3) (x : Fin 3 → ℝ) :
    partialDeriv i (fun y : Fin 3 → ℝ => y j) x = if i = j then 1 else 0 := by
  rw [partialDeriv, (hasFDerivAt_apply (𝕜 := ℝ) j x).fderiv]
  simp [Pi.single_apply, eq_comm]

/-- A function of `s` and `z` is as smooth in the position. -/
theorem contDiff_profile (h : ContDiff ℝ n (Function.uncurry α)) :
    ContDiff ℝ n fun x : Fin 3 → ℝ => α (radSq x) (x 2) :=
  h.comp (contDiff_radSq.prodMk (contDiff_pi.1 contDiff_id 2))

/-- The partial derivatives of a function of `s = x² + y²` and of `z`. -/
theorem partialDeriv_profile (h : Differentiable ℝ (Function.uncurry α)) (i : Fin 3)
    (x : Fin 3 → ℝ) :
    partialDeriv i (fun y => α (radSq y) (y 2)) x
      = deriv (fun s => α s (x 2)) (radSq x) * ![2 * x 0, 2 * x 1, 0] i
        + deriv (α (radSq x)) (x 2) * ![0, 0, 1] i := by
  set L := fderiv ℝ (Function.uncurry α) (radSq x, x 2) with hL
  have hu := (h (radSq x, x 2)).hasFDerivAt
  have h1 : deriv (fun s => α s (x 2)) (radSq x) = L (1, 0) :=
    (hu.comp_hasDerivAt (f := fun s : ℝ => (s, x 2)) (radSq x)
      ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))).deriv
  have h2 : deriv (α (radSq x)) (x 2) = L (0, 1) :=
    (hu.comp_hasDerivAt (f := fun z : ℝ => (radSq x, z)) (x 2)
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))).deriv
  have hs : HasFDerivAt radSq _ x :=
    ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) x).pow 2).add
      ((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) x).pow 2)
  have hc := hu.comp x (hs.prodMk (hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) x))
  have e : fderiv ℝ (fun y => α (radSq y) (y 2)) x = _ := hc.fderiv
  have key : ∀ a b : ℝ, L (a, b) = a * L (1, 0) + b * L (0, 1) := by
    intro a b
    rw [show (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) by simp, map_add,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [partialDeriv, e, h1, h2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ← hL, key]
  fin_cases i <;> simp [mul_comm]

end PhysicsMath.Mathematics
