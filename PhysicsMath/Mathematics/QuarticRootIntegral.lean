module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The integral `∫₀^∞ (√(1 + x⁴) - x²) dx`

It equals `(2/3) ∫₀^∞ dx/√(1 + x⁴)`, by one integration by parts.

## Main results
- `integrableOn_inv_sqrt_one_add_pow_four`, `integrableOn_sqrt_one_add_pow_four_sub_sq`
- `integral_sqrt_one_add_pow_four_sub_sq`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Real MeasureTheory Set Filter
open scoped Topology

private theorem sq_le_sqrt_one_add_pow_four (x : ℝ) : x ^ 2 ≤ √(1 + x ^ 4) :=
  le_sqrt_of_sq_le (by rw [← pow_mul]; exact le_add_of_nonneg_left zero_le_one)

private theorem one_le_sqrt_one_add_pow_four (x : ℝ) : 1 ≤ √(1 + x ^ 4) :=
  le_sqrt_of_sq_le (by rw [one_pow]; exact le_add_of_nonneg_right (by positivity))

/-- `√(1 + x⁴) - x² = 1/(√(1 + x⁴) + x²)`. -/
private theorem sqrt_sub_sq_eq (x : ℝ) : √(1 + x ^ 4) - x ^ 2 = (√(1 + x ^ 4) + x ^ 2)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  have h : √(1 + x ^ 4) ^ 2 = 1 + x ^ 4 := sq_sqrt (by positivity)
  linear_combination h

theorem integrableOn_inv_sqrt_one_add_pow_four :
    IntegrableOn (fun x : ℝ => (√(1 + x ^ 4))⁻¹) (Ioi 0) := by
  have h := integrable_inv_one_add_sq.const_mul (2 : ℝ)
  refine (h.integrableOn (s := Ioi 0)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun x => ?_)
  have h1 := one_le_sqrt_one_add_pow_four x
  have h0 : 0 < √(1 + x ^ 4) := one_pos.trans_le h1
  rw [Real.norm_of_nonneg (inv_nonneg.2 h0.le), ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ h0 (by positivity), one_mul]
  have h2 := sq_le_sqrt_one_add_pow_four x
  linarith

theorem integrableOn_sqrt_one_add_pow_four_sub_sq :
    IntegrableOn (fun x : ℝ => √(1 + x ^ 4) - x ^ 2) (Ioi 0) := by
  refine integrableOn_inv_sqrt_one_add_pow_four.mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun x => ?_)
  have h0 : 0 < √(1 + x ^ 4) := one_pos.trans_le (one_le_sqrt_one_add_pow_four x)
  rw [sqrt_sub_sq_eq, Real.norm_of_nonneg (inv_nonneg.2 (by positivity))]
  exact inv_anti₀ h0 (le_add_of_nonneg_right (sq_nonneg x))

/-- `∫₀^∞ (√(1 + x⁴) - x²) dx = (2/3) ∫₀^∞ dx/√(1 + x⁴)`. -/
theorem integral_sqrt_one_add_pow_four_sub_sq :
    ∫ x in Ioi (0 : ℝ), (√(1 + x ^ 4) - x ^ 2)
      = 2 / 3 * ∫ x in Ioi (0 : ℝ), (√(1 + x ^ 4))⁻¹ := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => x * (√(1 + x ^ 4) - x ^ 2))
      (3 * (√(1 + x ^ 4) - x ^ 2) - 2 * (√(1 + x ^ 4))⁻¹) x := by
    intro x
    have h0 : (0 : ℝ) < 1 + x ^ 4 := by positivity
    have h := (hasDerivAt_id x).mul
      ((((hasDerivAt_pow 4 x).const_add 1).sqrt h0.ne').sub (hasDerivAt_pow 2 x))
    refine h.congr_deriv ?_
    have h1 : √(1 + x ^ 4) ≠ 0 := (sqrt_pos.2 h0).ne'
    have h2 : √(1 + x ^ 4) ^ 2 = 1 + x ^ 4 := sq_sqrt h0.le
    simp only [id_eq, one_mul, Pi.sub_apply, Nat.cast_ofNat]
    field_simp
    linear_combination (-4 : ℝ) * h2
  have hlim : Tendsto (fun x : ℝ => x * (√(1 + x ^ 4) - x ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun x : ℝ => x⁻¹) ?_ ?_ tendsto_inv_atTop_zero
    · filter_upwards [eventually_ge_atTop 0] with x hx
      exact mul_nonneg hx (sub_nonneg.2 (sq_le_sqrt_one_add_pow_four x))
    · filter_upwards [eventually_gt_atTop 0] with x hx
      have h2 := sq_le_sqrt_one_add_pow_four x
      have hx2 := pow_pos hx 2
      rw [sqrt_sub_sq_eq, ← div_eq_mul_inv, inv_eq_one_div,
        div_le_div_iff₀ (by linarith) hx, one_mul, ← sq]
      linarith
  have hi := (integrableOn_sqrt_one_add_pow_four_sub_sq.const_mul 3).sub
    (integrableOn_inv_sqrt_one_add_pow_four.const_mul 2)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun x _ => hd x) hi hlim
  rw [integral_sub (integrableOn_sqrt_one_add_pow_four_sub_sq.const_mul 3)
    (integrableOn_inv_sqrt_one_add_pow_four.const_mul 2), integral_const_mul,
    integral_const_mul, zero_mul, sub_zero] at h
  linear_combination h / 3

end PhysicsMath.Mathematics
