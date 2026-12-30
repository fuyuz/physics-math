module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import PhysicsMath.Mathematics.PartialDeriv

/-!
# Derivatives along the real and the imaginary axis

For a function on the complex plane that is differentiable over the reals, `∂_x` and `∂_y` are the
derivatives along `1` and `i`. For a holomorphic function `∂_x f = f'` and `∂_y f = i f'`. A
function `g (x₁ + i x₂)` of the coordinates of `Fin 4 → ℝ` has the partial derivatives
`∂_1 = ∂_x g`, `∂_2 = ∂_y g` and no others. Pure analysis; no physical assumption is used.

## Main definitions
- `xDeriv f`, `yDeriv f`
- `complexCoord x = x₁ + i x₂`

## Main results
- `xDeriv_holomorphic`, `yDeriv_holomorphic`
- `partialDeriv_comp_complexCoord`, `partialDeriv_partialDeriv_comp_complexCoord`
-/

@[expose] public section

open Complex Filter
open scoped ContDiff Topology ComplexConjugate

namespace PhysicsMath.Mathematics

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f g : ℂ → E} {z : ℂ}

/-- The derivative `∂_x f` along the real axis. -/
noncomputable def xDeriv (f : ℂ → E) (z : ℂ) : E := fderiv ℝ f z 1

/-- The derivative `∂_y f` along the imaginary axis. -/
noncomputable def yDeriv (f : ℂ → E) (z : ℂ) : E := fderiv ℝ f z I

theorem xDeriv_congr (h : f =ᶠ[𝓝 z] g) : xDeriv f z = xDeriv g z := by
  rw [xDeriv, xDeriv, h.fderiv_eq]

theorem yDeriv_congr (h : f =ᶠ[𝓝 z] g) : yDeriv f z = yDeriv g z := by
  rw [yDeriv, yDeriv, h.fderiv_eq]

theorem xDeriv_clm_comp (L : E →L[ℝ] F) (hf : DifferentiableAt ℝ f z) :
    xDeriv (fun w => L (f w)) z = L (xDeriv f z) := by
  have h : HasFDerivAt (fun w => L (f w)) (L.comp (fderiv ℝ f z)) z :=
    L.hasFDerivAt.comp z hf.hasFDerivAt
  rw [xDeriv, h.fderiv]
  rfl

theorem yDeriv_clm_comp (L : E →L[ℝ] F) (hf : DifferentiableAt ℝ f z) :
    yDeriv (fun w => L (f w)) z = L (yDeriv f z) := by
  have h : HasFDerivAt (fun w => L (f w)) (L.comp (fderiv ℝ f z)) z :=
    L.hasFDerivAt.comp z hf.hasFDerivAt
  rw [yDeriv, h.fderiv]
  rfl

theorem contDiffAt_xDeriv {n : ℕ∞ω} (hf : ContDiffAt ℝ (n + 1) f z) :
    ContDiffAt ℝ n (xDeriv f) z :=
  (hf.fderiv_right le_rfl).clm_apply contDiffAt_const

theorem contDiffAt_yDeriv {n : ℕ∞ω} (hf : ContDiffAt ℝ (n + 1) f z) :
    ContDiffAt ℝ n (yDeriv f) z :=
  (hf.fderiv_right le_rfl).clm_apply contDiffAt_const

/-- For a holomorphic function `∂_x f = f'`. -/
theorem xDeriv_holomorphic {f : ℂ → ℂ} {f' : ℂ} (hf : HasDerivAt f f' z) : xDeriv f z = f' := by
  have h := (hf.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [xDeriv, h]
  simp

/-- For a holomorphic function `∂_y f = i f'`. -/
theorem yDeriv_holomorphic {f : ℂ → ℂ} {f' : ℂ} (hf : HasDerivAt f f' z) :
    yDeriv f z = I * f' := by
  have h := (hf.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [yDeriv, h]
  simp

theorem xDeriv_conj {f : ℂ → ℂ} (hf : DifferentiableAt ℝ f z) :
    xDeriv (fun w => conj (f w)) z = conj (xDeriv f z) :=
  xDeriv_clm_comp (conjCLE : ℂ →L[ℝ] ℂ) hf

theorem yDeriv_conj {f : ℂ → ℂ} (hf : DifferentiableAt ℝ f z) :
    yDeriv (fun w => conj (f w)) z = conj (yDeriv f z) :=
  yDeriv_clm_comp (conjCLE : ℂ →L[ℝ] ℂ) hf

/-- A function that is holomorphic on an open set is twice differentiable over the reals there. -/
theorem contDiffAt_of_differentiableOn {f : ℂ → ℂ} {s : Set ℂ} (hf : DifferentiableOn ℂ f s)
    (hs : IsOpen s) (hz : z ∈ s) {n : ℕ∞ω} : ContDiffAt ℝ n f z :=
  ((hf.analyticAt (hs.mem_nhds hz)).contDiffAt).restrict_scalars ℝ

/-- The complex coordinate `x₁ + i x₂` of an event `(t, x₁, x₂, x₃)`. -/
noncomputable def complexCoord : (Fin 4 → ℝ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).smulRight 1
    + (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2).smulRight I

theorem complexCoord_apply (x : Fin 4 → ℝ) : complexCoord x = (x 1 : ℂ) + (x 2 : ℂ) * I := by
  simp [complexCoord, Complex.real_smul]

/-- The values of the complex coordinate on the basis vectors: `0, 1, i, 0`. -/
theorem complexCoord_single (κ : Fin 4) :
    complexCoord (Pi.single κ 1) = (![0, 1, I, 0] : Fin 4 → ℂ) κ := by
  rw [complexCoord_apply]
  fin_cases κ <;> simp

/-- The chain rule for a function of a linear combination `L` of the coordinates. -/
theorem partialDeriv_comp_planeClm (L : (Fin 4 → ℝ) →L[ℝ] ℂ) {x : Fin 4 → ℝ}
    (hg : DifferentiableAt ℝ g (L x)) (κ : Fin 4) :
    partialDeriv κ (fun y => g (L y)) x = fderiv ℝ g (L x) (L (Pi.single κ 1)) := by
  have h : HasFDerivAt (fun y => g (L y)) ((fderiv ℝ g (L x)).comp L) x :=
    hg.hasFDerivAt.comp x L.hasFDerivAt
  rw [partialDeriv, h.fderiv, ContinuousLinearMap.comp_apply]

theorem partialDeriv_partialDeriv_comp_planeClm (L : (Fin 4 → ℝ) →L[ℝ] ℂ) {x : Fin 4 → ℝ}
    (hg : ContDiffAt ℝ 2 g (L x)) (α β : Fin 4) :
    partialDeriv α (partialDeriv β fun y => g (L y)) x
      = fderiv ℝ (fun w => fderiv ℝ g w (L (Pi.single β 1))) (L x) (L (Pi.single α 1)) := by
  have hev : ∀ᶠ w in 𝓝 (L x), DifferentiableAt ℝ g w :=
    (hg.eventually (by simp)).mono fun w hw => hw.differentiableAt two_ne_zero
  have h1 : partialDeriv β (fun y => g (L y))
      =ᶠ[𝓝 x] fun y => fderiv ℝ g (L y) (L (Pi.single β 1)) :=
    (L.continuous.continuousAt.eventually hev).mono fun y hy => partialDeriv_comp_planeClm L hy β
  have h2 : DifferentiableAt ℝ (fun w => fderiv ℝ g w (L (Pi.single β 1))) (L x) :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  rw [partialDeriv, h1.fderiv_eq]
  exact partialDeriv_comp_planeClm L h2 α

theorem partialDeriv_comp_complexCoord {x : Fin 4 → ℝ}
    (hg : DifferentiableAt ℝ g (complexCoord x)) (κ : Fin 4) :
    partialDeriv κ (fun y => g (complexCoord y)) x
      = fderiv ℝ g (complexCoord x) ((![0, 1, I, 0] : Fin 4 → ℂ) κ) := by
  rw [partialDeriv_comp_planeClm complexCoord hg, complexCoord_single]

theorem partialDeriv_partialDeriv_comp_complexCoord {x : Fin 4 → ℝ}
    (hg : ContDiffAt ℝ 2 g (complexCoord x)) (α β : Fin 4) :
    partialDeriv α (partialDeriv β fun y => g (complexCoord y)) x
      = fderiv ℝ (fun w => fderiv ℝ g w ((![0, 1, I, 0] : Fin 4 → ℂ) β)) (complexCoord x)
          ((![0, 1, I, 0] : Fin 4 → ℂ) α) := by
  rw [partialDeriv_partialDeriv_comp_planeClm complexCoord hg, complexCoord_single,
    complexCoord_single]

end PhysicsMath.Mathematics
