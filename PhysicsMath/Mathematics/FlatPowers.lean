module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Flat functions with a power

The function `w^{-p} e^{-b/w}` for `w > 0`, `0` for `w ≤ 0`, with `b > 0`, is differentiable
everywhere for every real `p`. Pure analysis; no physical assumption is used.

## Main results
- `hasDerivAt_flatPow`
-/

@[expose] public section

open Filter Real Set
open scoped Topology

namespace PhysicsMath.Mathematics

/-- `w^{-p} e^{-b/w}` for `w > 0`, and `0` for `w ≤ 0`. -/
noncomputable def flatPow (p b w : ℝ) : ℝ := if 0 < w then w ^ (-p) * exp (-b / w) else 0

theorem flatPow_of_pos {p b w : ℝ} (hw : 0 < w) : flatPow p b w = w ^ (-p) * exp (-b / w) :=
  ite_eq_left hw

theorem flatPow_of_nonpos {p b w : ℝ} (hw : w ≤ 0) : flatPow p b w = 0 :=
  ite_eq_right hw.not_gt

theorem flatPow_pos {p b w : ℝ} (hw : 0 < w) : 0 < flatPow p b w := by
  rw [flatPow_of_pos hw]
  exact mul_pos (rpow_pos_of_pos hw _) (exp_pos _)

/-- Lowering the exponent by one is multiplying by `w`. -/
theorem flatPow_eq_mul (p b w : ℝ) : flatPow p b w = w * flatPow (p + 1) b w := by
  rcases lt_or_ge 0 w with hw | hw
  · rw [flatPow_of_pos hw, flatPow_of_pos hw, show -p = 1 + -(p + 1) by ring, rpow_add hw,
      rpow_one, mul_assoc]
  · rw [flatPow_of_nonpos hw, flatPow_of_nonpos hw, mul_zero]

private theorem tendsto_flatPow_zero (p : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (flatPow p b) (𝓝 0) (𝓝 0) := by
  have h : Tendsto (flatPow p b) (𝓝[>] 0) (𝓝 0) := by
    refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p b hb).comp
      tendsto_inv_nhdsGT_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
    rw [Function.comp_apply, flatPow_of_pos hw, inv_rpow hw.le, ← rpow_neg hw.le,
      div_eq_mul_inv]
  have h' : Tendsto (flatPow p b) (𝓝[≤] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (flatPow_of_nonpos hw).symm
  have hsup := h'.sup h
  rwa [nhdsLE_sup_nhdsGT] at hsup

theorem hasDerivAt_flatPow (p : ℝ) {b : ℝ} (hb : 0 < b) (w : ℝ) :
    HasDerivAt (flatPow p b) (b * flatPow (p + 2) b w - p * flatPow (p + 1) b w) w := by
  rcases lt_trichotomy w 0 with hw | rfl | hw
  · rw [flatPow_of_nonpos hw.le, flatPow_of_nonpos hw.le, mul_zero, mul_zero, sub_zero]
    refine (hasDerivAt_const w (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds hw] with x hx using flatPow_of_nonpos hx.le
  · rw [flatPow_of_nonpos le_rfl, flatPow_of_nonpos le_rfl, mul_zero, mul_zero, sub_zero,
      hasDerivAt_iff_tendsto_slope]
    refine ((tendsto_flatPow_zero (p + 1) hb).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
    rw [slope_def_field, flatPow_of_nonpos (le_refl (0 : ℝ)), sub_zero, sub_zero,
      flatPow_eq_mul p, mul_div_cancel_left₀ _ hx]
  · have h1 := (hasDerivAt_id w).rpow_const (p := -p) (Or.inl hw.ne')
    have h2 := ((hasDerivAt_inv hw.ne').const_mul (-b)).exp
    have h := h1.mul h2
    have e : flatPow p b =ᶠ[𝓝 w] fun x => id x ^ (-p) * exp (-b * x⁻¹) := by
      filter_upwards [eventually_gt_nhds hw] with x hx
      rw [flatPow_of_pos hx, id_eq, div_eq_mul_inv]
    refine (h.congr_of_eventuallyEq e).congr_deriv ?_
    have e1 : w ^ (-(p + 1)) = w ^ (-p) * w⁻¹ := by
      rw [neg_add, rpow_add hw, rpow_neg_one]
    have e2 : w ^ (-(p + 2)) = w ^ (-p) * (w ^ 2)⁻¹ := by
      rw [neg_add, rpow_add hw, rpow_neg hw.le 2, rpow_two]
    have e3 : w ^ (-p - 1) = w ^ (-p) * w⁻¹ := by
      rw [sub_eq_add_neg, rpow_add hw, rpow_neg_one]
    rw [flatPow_of_pos hw, flatPow_of_pos hw, e1, e2, id_eq, e3, div_eq_mul_inv]
    ring

theorem continuous_flatPow (p : ℝ) {b : ℝ} (hb : 0 < b) : Continuous (flatPow p b) :=
  continuous_iff_continuousAt.2 fun w => (hasDerivAt_flatPow p hb w).continuousAt

end PhysicsMath.Mathematics
