module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import PhysicsMath.Mathematics.BoseOccupation

/-!
# The hyperbolic cotangent and `x/(eˣ - 1)`

Pure mathematics used for thermal averages.

## Main definitions
- `thermalCoth y`: `coth y`

## Main results
- `thermalCoth_eq`: `coth y = 1 + 2/(e^{2y} - 1)`
- `thermalCoth_antitoneOn`, `tendsto_thermalCoth_atTop`
- `integral_mul_bose_bounds`: bounds on `∫₀ᵘ x/(eˣ - 1) dx`
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace PhysicsMath.Mathematics

/-- The hyperbolic cotangent `cosh y / sinh y`. -/
noncomputable def thermalCoth (y : ℝ) : ℝ := Real.cosh y / Real.sinh y

/-- `coth y = 1 + 2 n(2y)` with Bose's occupation number `n`. -/
theorem thermalCoth_eq {y : ℝ} (hy : 0 < y) : thermalCoth y = 1 + 2 * bose (2 * y) := by
  have h1 : Real.exp y * Real.exp (-y) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : Real.exp (2 * y) = Real.exp y * Real.exp y := by rw [two_mul, Real.exp_add]
  have h3 : Real.exp (2 * y) - 1 ≠ 0 :=
    (sub_pos.2 (Real.one_lt_exp_iff.2 (mul_pos two_pos hy))).ne'
  have h4 := (Real.sinh_pos_iff.2 hy).ne'
  have h5 : bose (2 * y) * (Real.exp (2 * y) - 1) = 1 := by
    rw [bose, inv_mul_cancel₀ h3]
  have h6 : Real.cosh y = (1 + 2 * bose (2 * y)) * Real.sinh y := by
    rw [Real.cosh_eq, Real.sinh_eq]
    linear_combination (-Real.exp (-y)) * h5 + bose (2 * y) * Real.exp y * h1
      + bose (2 * y) * Real.exp (-y) * h2
  rw [thermalCoth, div_eq_iff h4, h6]

/-- `coth` decreases on the positive numbers. -/
theorem thermalCoth_antitoneOn : AntitoneOn thermalCoth (Ioi 0) := by
  intro a ha b hb hab
  have ha' : (0 : ℝ) < a := ha
  have h : 0 < Real.exp (2 * a) - 1 :=
    sub_pos.2 (Real.one_lt_exp_iff.2 (mul_pos two_pos ha'))
  rw [thermalCoth_eq ha, thermalCoth_eq hb, bose, bose]
  gcongr

/-- `coth y → 1` for `y → ∞`. -/
theorem tendsto_thermalCoth_atTop : Tendsto thermalCoth atTop (𝓝 1) := by
  have h : Tendsto (fun y : ℝ => 1 + 2 * (Real.exp (2 * y) - 1)⁻¹) atTop (𝓝 (1 + 2 * 0)) := by
    refine tendsto_const_nhds.add (tendsto_const_nhds.mul (Tendsto.inv_tendsto_atTop ?_))
    exact tendsto_atTop_add_const_right _ _
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop two_pos))
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  rw [thermalCoth_eq hy, bose]

/-- `x/(eˣ - 1) ≤ 1` for `x ≥ 0`. -/
theorem mul_bose_le_one {x : ℝ} (hx : 0 ≤ x) : x * bose x ≤ 1 := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  have h : 0 < Real.exp x - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 hx)
  rw [bose, ← div_eq_mul_inv, div_le_one h]
  linarith [Real.add_one_le_exp x]

/-- `e^{-x} ≤ x/(eˣ - 1)` for `x > 0`. -/
theorem exp_neg_le_mul_bose {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ x * bose x := by
  have h : 0 < Real.exp x - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 hx)
  have h1 : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [bose, ← div_eq_mul_inv, le_div_iff₀ h]
  linear_combination h1 + Real.add_one_le_exp (-x)

/-- `x/(eˣ - 1)` is integrable from `0`. -/
theorem intervalIntegrable_mul_bose {u : ℝ} (hu : 0 ≤ u) :
    IntervalIntegrable (fun x => x * bose x) volume 0 u := by
  refine IntervalIntegrable.mono_fun' (g := fun _ => (1 : ℝ)) intervalIntegrable_const ?_ ?_
  · have h : Measurable fun x : ℝ => x * bose x := by
      unfold bose
      fun_prop
    exact h.aestronglyMeasurable
  · rw [uIoc_of_le hu]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have h0 : 0 ≤ bose x :=
      inv_nonneg.2 (sub_nonneg.2 (Real.one_le_exp hx.1.le))
    rw [Real.norm_of_nonneg (mul_nonneg hx.1.le h0)]
    exact mul_bose_le_one hx.1.le

/-- `u e^{-u} ≤ ∫₀ᵘ x/(eˣ - 1) dx ≤ u`. -/
theorem integral_mul_bose_bounds {u : ℝ} (hu : 0 < u) :
    u * Real.exp (-u) ≤ ∫ x in (0 : ℝ)..u, x * bose x ∧ ∫ x in (0 : ℝ)..u, x * bose x ≤ u := by
  have hi := intervalIntegrable_mul_bose hu.le
  constructor
  · have h := intervalIntegral.integral_mono_on_of_le_Ioo hu.le
      (intervalIntegrable_const (c := Real.exp (-u))) hi fun x hx =>
        (Real.exp_le_exp.2 (neg_le_neg hx.2.le)).trans (exp_neg_le_mul_bose hx.1)
    simpa using h
  · have h := intervalIntegral.integral_mono_on hu.le hi
      (intervalIntegrable_const (c := (1 : ℝ))) fun x hx => mul_bose_le_one hx.1
    simpa using h

end PhysicsMath.Mathematics
