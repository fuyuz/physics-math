module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.Mathematics.PartialDeriv

/-!
# Fourier modes along a plane that grow or decay across it

`(a cos θ + b sin θ) e^{σz}` with `θ = k_x x + k_y y`, on `ℝ³`: their partial derivatives are again
such modes. Pure analysis; no physical assumption is used.

## Main definitions
- `planeMode kx ky σ a b`
- `alongField B f`: `(B·∇) f` for a constant `B`

## Main results
- `partialDeriv_planeMode`, `alongField_planeMode`
-/

@[expose] public section

open Matrix
open scoped ContDiff

namespace PhysicsMath.Mathematics

/-- The derivative `(B·∇) f` along a uniform field. -/
noncomputable def alongField (B : Fin 3 → ℝ) (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ j, B j * partialDeriv j f x

/-- `(a cos(k·x) + b sin(k·x)) e^{σz}` with a horizontal wave vector `k`. -/
noncomputable def planeMode (kx ky σ a b : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (a * Real.cos (kx * x 0 + ky * x 1) + b * Real.sin (kx * x 0 + ky * x 1)) * Real.exp (σ * x 2)

variable {kx ky σ a b : ℝ} {B : Fin 3 → ℝ}

theorem contDiff_planeMode {n : ℕ∞ω} : ContDiff ℝ n (planeMode kx ky σ a b) := by
  have hx : ∀ i : Fin 3, ContDiff ℝ n fun x : Fin 3 → ℝ => x i := contDiff_pi.1 contDiff_id
  have hθ : ContDiff ℝ n fun x : Fin 3 → ℝ => kx * x 0 + ky * x 1 :=
    (contDiff_const.mul (hx 0)).add (contDiff_const.mul (hx 1))
  exact ((contDiff_const.mul hθ.cos).add (contDiff_const.mul hθ.sin)).mul
    (contDiff_const.mul (hx 2)).exp

/-- The derivatives of a mode are modes. -/
theorem partialDeriv_planeMode (i : Fin 3) :
    partialDeriv i (planeMode kx ky σ a b)
      = planeMode kx ky σ (![kx * b, ky * b, σ * a] i) (![-(kx * a), -(ky * a), σ * b] i) := by
  funext x
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) x
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) x
  have h2 := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) x
  have hθ := (h0.const_mul kx).add (h1.const_mul ky)
  have h := ((hθ.cos.const_mul a).add (hθ.sin.const_mul b)).mul (h2.const_mul σ).exp
  have e : fderiv ℝ (planeMode kx ky σ a b) x = _ := h.fderiv
  rw [partialDeriv, e]
  fin_cases i <;> simp [planeMode] <;> ring

theorem alongField_planeMode (hB : B 2 = 0) :
    alongField B (planeMode kx ky σ a b)
      = planeMode kx ky σ ((kx * B 0 + ky * B 1) * b) (-((kx * B 0 + ky * B 1) * a)) := by
  funext x
  simp only [alongField, partialDeriv_planeMode, Fin.sum_univ_three, hB, Matrix.cons_val]
  simp only [planeMode]
  ring

end PhysicsMath.Mathematics
