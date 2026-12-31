module

public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The Riesz map of a real Hilbert space as a linear map

Over `ℝ` the Riesz map `E ≃ E*` is linear, not only conjugate linear. This gives the derivative of
a gradient and of the unit vector.

## Main results
- `rieszReal`: the Riesz map as a continuous linear equivalence
- `hasDerivAt_rieszReal_iff`: derivatives of curves in `E` and in its dual
- `hasFDerivAt_gradient`, `inner_fderiv_gradient`: the derivative of the gradient
- `hasFDerivAt_norm_of_ne_zero`: the derivative of the norm
-/

@[expose] public section

open InnerProductSpace
open scoped RealInnerProductSpace Gradient ContDiff

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The Riesz map `v ↦ ⟨v, ·⟩` of a real Hilbert space. -/
noncomputable def rieszReal : E ≃L[ℝ] (E →L[ℝ] ℝ) :=
  { toFun := toDual ℝ E
    invFun := (toDual ℝ E).symm
    map_add' := map_add (toDual ℝ E)
    map_smul' := fun c v => by simp
    left_inv := (toDual ℝ E).symm_apply_apply
    right_inv := (toDual ℝ E).apply_symm_apply
    continuous_toFun := (toDual ℝ E).continuous
    continuous_invFun := (toDual ℝ E).symm.continuous }

@[simp] theorem rieszReal_apply (v w : E) : rieszReal v w = ⟪v, w⟫ := by
  simp [rieszReal]

theorem gradient_eq_rieszReal_symm (f : E → ℝ) :
    gradient f = fun x => (rieszReal (E := E)).symm (fderiv ℝ f x) := rfl

theorem inner_gradient (f : E → ℝ) (x v : E) : ⟪gradient f x, v⟫ = fderiv ℝ f x v := by
  rw [← rieszReal_apply, gradient_eq_rieszReal_symm]
  simp only [ContinuousLinearEquiv.apply_symm_apply]

/-- A curve in `E` has the derivative `f'` exactly if its image in the dual has the image of
`f'`. -/
theorem hasDerivAt_rieszReal_iff {f : ℝ → E} {f' : E} {t : ℝ} :
    HasDerivAt (fun s => rieszReal (f s)) (rieszReal f') t ↔ HasDerivAt f f' t := by
  constructor <;> intro h
  · have h' := (rieszReal (E := E)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h
    simpa [Function.comp_def] using h'
  · exact (rieszReal (E := E)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

theorem contDiffOn_gradient {f : E → ℝ} {U : Set E} (hU : IsOpen U) {m : WithTop ℕ∞}
    (hf : ContDiffOn ℝ (m + 1) f U) : ContDiffOn ℝ m (gradient f) U :=
  (rieszReal (E := E)).symm.toContinuousLinearMap.contDiff.comp_contDiffOn
    (hf.fderiv_of_isOpen hU le_rfl)

theorem hasFDerivAt_gradient {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    HasFDerivAt (gradient f)
      ((rieszReal (E := E)).symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ f) x)) x := by
  have h : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact (rieszReal (E := E)).symm.toContinuousLinearMap.hasFDerivAt.comp x h.hasFDerivAt

/-- `⟨D(∇f) u, v⟩` is the second derivative of `f`. -/
theorem inner_fderiv_gradient {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    ⟪fderiv ℝ (gradient f) x u, v⟫ = fderiv ℝ (fderiv ℝ f) x u v := by
  rw [(hasFDerivAt_gradient hf).fderiv, ← rieszReal_apply]
  simp

omit [CompleteSpace E] in
/-- The derivative of the norm away from `0`. -/
theorem hasFDerivAt_norm_of_ne_zero {v : E} (hv : v ≠ 0) :
    HasFDerivAt (fun w : E => ‖w‖) (‖v‖⁻¹ • innerSL ℝ v) v := by
  have h := ((hasStrictFDerivAt_norm_sq v).hasFDerivAt).sqrt
    (pow_ne_zero 2 (norm_ne_zero_iff.2 hv))
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  refine h.congr_fderiv ?_
  ext w
  simp only [one_div, mul_inv, smul_apply, coe_innerSL_apply, nsmul_eq_mul, Nat.cast_ofNat,
    smul_eq_mul]
  ring

end PhysicsMath.Mathematics
