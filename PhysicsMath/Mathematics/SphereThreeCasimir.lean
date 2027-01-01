module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import PhysicsMath.Mathematics.SphereThreeFrame

/-!
# The Laplacian of the three-sphere and the two Casimir operators of `SU(2) × SU(2)`

The Laplacian of the unit sphere `S³ ⊂ ℝ⁴`, applied to a function `F` on `ℝ⁴`, is
`ΔF - ∂ᵣ²F - 3 ∂ᵣF` at a point of the sphere. It is the sum of the squares of the derivatives
along the three vector fields of the quaternionic frame, and also of those of the mirrored frame:
the Casimir operators of the right and of the left multiplication by `SU(2)` agree. The functions
`(x₀ + i x₁)^l` are eigenfunctions with the eigenvalue `-l (l + 2)`. Pure mathematics; no physical
assumption is used.

## Main definitions
- `sphereThreeLaplacian F x`
- `rightFrameMap a`, `leftFrameMap a`: the linear maps `x ↦ x eₐ`, `x ↦ eₐ x`
- `sphereMonomial l x = (x₀ + i x₁)^l`

## Main results
- `sum_frameDeriv_rightFrameMap`, `sum_frameDeriv_leftFrameMap`
- `sphereThreeLaplacian_sphereMonomial`
-/

@[expose] public section

open Matrix Complex
open scoped ContDiff

namespace PhysicsMath.Mathematics

variable {F : (Fin 4 → ℝ) → ℂ} {x : Fin 4 → ℝ}

/-- The Laplacian of `S³` at a point `x` of the unit sphere, `ΔF - F''(x, x) - 3 F'(x)`. -/
noncomputable def sphereThreeLaplacian (F : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) : ℂ :=
  (∑ i, fderiv ℝ (fderiv ℝ F) x (Pi.single i 1) (Pi.single i 1))
    - fderiv ℝ (fderiv ℝ F) x x x - 3 * fderiv ℝ F x x

/-- The matrices of the right multiplication by the three imaginary units. -/
def rightFrameMatrix : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![!![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0],
    !![0, 0, -1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, -1, 0, 0],
    !![0, 0, 0, -1; 0, 0, -1, 0; 0, 1, 0, 0; 1, 0, 0, 0]]

/-- The matrices of the left multiplication by the three imaginary units. -/
def leftFrameMatrix : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![!![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0],
    !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0],
    !![0, 0, 0, -1; 0, 0, 1, 0; 0, -1, 0, 0; 1, 0, 0, 0]]

/-- The linear vector field `x ↦ x eₐ`. -/
noncomputable def rightFrameMap (a : Fin 3) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  LinearMap.toContinuousLinearMap (rightFrameMatrix a).mulVecLin

/-- The linear vector field `x ↦ eₐ x`. -/
noncomputable def leftFrameMap (a : Fin 3) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  LinearMap.toContinuousLinearMap (leftFrameMatrix a).mulVecLin

/-- The right frame is `quaternionFrame`. -/
theorem rightFrameMap_apply (a : Fin 3) (x : Fin 4 → ℝ) :
    rightFrameMap a x = quaternionFrame x a := by
  change rightFrameMatrix a *ᵥ x = _
  funext i
  fin_cases a <;> fin_cases i <;>
    simp [rightFrameMatrix, quaternionFrame, mulVec, dotProduct, Fin.sum_univ_four]

/-- The derivative of `F` along the linear vector field `M`. -/
noncomputable def frameDeriv (M : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) (F : (Fin 4 → ℝ) → ℂ)
    (x : Fin 4 → ℝ) : ℂ :=
  fderiv ℝ F x (M x)

private theorem frameDeriv_frameDeriv (hF : ContDiff ℝ 2 F)
    (M : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) (x : Fin 4 → ℝ) :
    frameDeriv M (frameDeriv M F) x
      = fderiv ℝ (fderiv ℝ F) x (M x) (M x) + fderiv ℝ F x (M (M x)) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have h : frameDeriv M F = fun y => fderiv ℝ F y (M y) := rfl
  rw [frameDeriv, h, fderiv_clm_apply hd M.differentiableAt, M.fderiv]
  simp [add_comm]

private theorem sum_frameDeriv_of (hF : ContDiff ℝ 2 F)
    (M : Fin 3 → (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) (hsq : ∀ a, M a (M a x) = -x)
    (hsum : ∀ i j, ∑ a, M a x i * M a x j = (if i = j then 1 else 0) - x i * x j) :
    ∑ a, frameDeriv (M a) (frameDeriv (M a) F) x = sphereThreeLaplacian F x := by
  set B := fderiv ℝ (fderiv ℝ F) x with hB
  have hexp : ∀ v w : Fin 4 → ℝ,
      B v w = ∑ i, ∑ j, (v i * w j : ℝ) • B (Pi.single i 1) (Pi.single j 1) := by
    intro v w
    have hb : ∀ u : Fin 4 → ℝ, u = ∑ i, u i • (Pi.single i 1 : Fin 4 → ℝ) := fun u => by
      conv_lhs => rw [← Finset.univ_sum_single u]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    conv_lhs => rw [hb v, hb w]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  have h2 : ∑ a, B (M a x) (M a x)
      = (∑ i, B (Pi.single i 1) (Pi.single i 1)) - B x x := by
    have e : ∑ a, B (M a x) (M a x)
        = ∑ i, ∑ j, (∑ a, M a x i * M a x j) • B (Pi.single i 1) (Pi.single j 1) := by
      rw [Finset.sum_congr rfl fun a _ => hexp (M a x) (M a x), Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => (Finset.sum_smul).symm
    rw [e, hexp x x]
    simp only [hsum, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [frameDeriv_frameDeriv hF, hsq, map_neg, ← hB, Finset.sum_add_distrib, h2]
  rw [sphereThreeLaplacian, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← hB]
  simp only [nsmul_eq_mul]
  push_cast
  ring

/-- **The Casimir operator of the right multiplication** is the Laplacian of `S³`. -/
theorem sum_frameDeriv_rightFrameMap (hF : ContDiff ℝ 2 F) (hx : x ⬝ᵥ x = 1) :
    ∑ a, frameDeriv (rightFrameMap a) (frameDeriv (rightFrameMap a) F) x
      = sphereThreeLaplacian F x := by
  have h1 : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 = 1 := by
    simpa [dotProduct, Fin.sum_univ_four] using hx
  refine sum_frameDeriv_of hF _ (fun a => ?_) fun i j => ?_
  · change rightFrameMatrix a *ᵥ (rightFrameMatrix a *ᵥ x) = -x
    funext i
    fin_cases a <;> fin_cases i <;>
      simp [rightFrameMatrix, mulVec, dotProduct, Fin.sum_univ_four]
  · change ∑ a, (rightFrameMatrix a *ᵥ x) i * (rightFrameMatrix a *ᵥ x) j = _
    fin_cases i <;> fin_cases j <;>
      simp [rightFrameMatrix, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three] <;>
      first
        | linear_combination h1
        | ring

/-- **The Casimir operator of the left multiplication** is the Laplacian of `S³` as well. -/
theorem sum_frameDeriv_leftFrameMap (hF : ContDiff ℝ 2 F) (hx : x ⬝ᵥ x = 1) :
    ∑ a, frameDeriv (leftFrameMap a) (frameDeriv (leftFrameMap a) F) x
      = sphereThreeLaplacian F x := by
  have h1 : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 = 1 := by
    simpa [dotProduct, Fin.sum_univ_four] using hx
  refine sum_frameDeriv_of hF _ (fun a => ?_) fun i j => ?_
  · change leftFrameMatrix a *ᵥ (leftFrameMatrix a *ᵥ x) = -x
    funext i
    fin_cases a <;> fin_cases i <;>
      simp [leftFrameMatrix, mulVec, dotProduct, Fin.sum_univ_four]
  · change ∑ a, (leftFrameMatrix a *ᵥ x) i * (leftFrameMatrix a *ᵥ x) j = _
    fin_cases i <;> fin_cases j <;>
      simp [leftFrameMatrix, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three] <;>
      first
        | linear_combination h1
        | ring

/-! ### Eigenfunctions -/

/-- The function `(x₀ + i x₁)^l`. -/
noncomputable def sphereMonomial (l : ℕ) (x : Fin 4 → ℝ) : ℂ := ((x 0 : ℂ) + I * x 1) ^ l

/-- The linear function `x₀ + i x₁`. -/
private noncomputable def complexCoordinate : (Fin 4 → ℝ) →L[ℝ] ℂ :=
  ofRealCLM.comp (ContinuousLinearMap.proj 0)
    + I • ofRealCLM.comp (ContinuousLinearMap.proj 1)

private theorem sphereMonomial_eq (l : ℕ) :
    sphereMonomial l = fun x => complexCoordinate x ^ l := by
  funext x
  simp [sphereMonomial, complexCoordinate]

theorem contDiff_sphereMonomial (l : ℕ) {n : ℕ∞ω} : ContDiff ℝ n (sphereMonomial l) := by
  rw [sphereMonomial_eq]
  exact complexCoordinate.contDiff.pow l

private theorem fderiv_sphereMonomial (l : ℕ) (x : Fin 4 → ℝ) :
    fderiv ℝ (sphereMonomial l) x
      = ((l : ℂ) * complexCoordinate x ^ (l - 1)) • complexCoordinate := by
  rw [sphereMonomial_eq, (complexCoordinate.hasFDerivAt.pow l).fderiv, nsmul_eq_mul]

private theorem fderiv_fderiv_sphereMonomial (l : ℕ) (x v w : Fin 4 → ℝ) :
    fderiv ℝ (fderiv ℝ (sphereMonomial l)) x v w
      = (l : ℂ) * ((l - 1 : ℕ) : ℂ) * complexCoordinate x ^ (l - 1 - 1) * complexCoordinate v
        * complexCoordinate w := by
  rw [funext (fderiv_sphereMonomial l)]
  have h := ((complexCoordinate.hasFDerivAt (x := x)).pow (l - 1)).const_mul (l : ℂ)
  rw [(h.smul_const complexCoordinate).fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, _root_.smul_apply, smul_eq_mul, nsmul_eq_mul]
  ring

/-- **The spectrum**: `(x₀ + i x₁)^l` is an eigenfunction of the Laplacian of `S³` with the
eigenvalue `-l (l + 2)`. -/
theorem sphereThreeLaplacian_sphereMonomial (l : ℕ) (x : Fin 4 → ℝ) :
    sphereThreeLaplacian (sphereMonomial l) x = -(l * (l + 2)) * sphereMonomial l x := by
  have h0 : ∑ i : Fin 4, complexCoordinate (Pi.single i 1)
      * complexCoordinate (Pi.single i 1) = 0 := by
    simp [complexCoordinate, Fin.sum_univ_four]
  have hΔ : ∑ i, fderiv ℝ (fderiv ℝ (sphereMonomial l)) x (Pi.single i 1) (Pi.single i 1)
      = 0 := by
    simp only [fderiv_fderiv_sphereMonomial, mul_assoc, ← Finset.mul_sum, h0, mul_zero]
  rw [sphereThreeLaplacian, hΔ, fderiv_fderiv_sphereMonomial, fderiv_sphereMonomial,
    _root_.smul_apply, smul_eq_mul, sphereMonomial_eq]
  rcases l with _ | _ | k
  · simp
  · simp
    ring
  · simp only [Nat.add_sub_cancel]
    push_cast
    ring

end PhysicsMath.Mathematics
