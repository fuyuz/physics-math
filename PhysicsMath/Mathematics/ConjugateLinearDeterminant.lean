module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Topology.Algebra.Module.Determinant

/-!
# The determinant of `h ↦ a h + c · conj h`

## Main results
- `det_smul_id_add_smul_conj`: the real determinant of `h ↦ a h + c h̄` on `ℂ` is `‖a‖² - ‖c‖²`
-/

@[expose] public section

open Complex ComplexConjugate

namespace PhysicsMath.Mathematics

/-- The map `h ↦ a h + c h̄` of the plane, linear over `ℝ`. -/
noncomputable def conjugateLinearMap (a c : ℂ) : ℂ →L[ℝ] ℂ :=
  a • ContinuousLinearMap.id ℝ ℂ + c • (conjCLE : ℂ →L[ℝ] ℂ)

@[simp]
theorem conjugateLinearMap_apply (a c h : ℂ) :
    conjugateLinearMap a c h = a * h + c * conj h := rfl

theorem det_conjugateLinearMap (a c : ℂ) :
    (conjugateLinearMap a c).det = ‖a‖ ^ 2 - ‖c‖ ^ 2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, coe_basisOneI_repr, coe_basisOneI,
    ContinuousLinearMap.coe_coe, conjugateLinearMap_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, map_one, conj_I, mul_one, add_re, add_im,
    mul_re, mul_im, neg_re, neg_im, I_re, I_im, Complex.sq_norm, normSq_apply]
  ring

end PhysicsMath.Mathematics
