module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Powers of `1/√(c + u²)`

Derivatives and integrals of the powers of `w(u) = 1/√(c + u²)`, `c > 0`. Pure analysis; no
physical assumption is used.

## Main results
- `hasDerivAt_inv_sqrt_add_sq_pow`
- `intervalIntegral_inv_sqrt_add_sq_cube`, `integral_inv_sqrt_add_sq_cube`
- `tendsto_mul_inv_sqrt_add_sq_atTop`
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace PhysicsMath.Mathematics

variable {c : ℝ}

/-- `d/du w^n = -n u w^(n+2)`. -/
theorem hasDerivAt_inv_sqrt_add_sq_pow (hc : 0 < c) (n : ℕ) (u : ℝ) :
    HasDerivAt (fun u => (√(c + u ^ 2))⁻¹ ^ n) (-(n * u * (√(c + u ^ 2))⁻¹ ^ (n + 2))) u := by
  have hp : 0 < c + u ^ 2 := add_pos_of_pos_of_nonneg hc (sq_nonneg u)
  have hs : √(c + u ^ 2) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  have h1 := (((hasDerivAt_pow 2 u).const_add c).sqrt hp.ne').fun_inv hs
  refine (h1.fun_pow n).congr_deriv ?_
  rcases n with _ | n
  · simp
  · simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, pow_succ, Nat.add_one_sub_one]
    field_simp

/-- An antiderivative of `w³` is `u w/c`. -/
theorem hasDerivAt_mul_inv_sqrt_add_sq (hc : 0 < c) (u : ℝ) :
    HasDerivAt (fun u => u * (√(c + u ^ 2))⁻¹ / c) ((√(c + u ^ 2))⁻¹ ^ 3) u := by
  have hp : 0 < c + u ^ 2 := add_pos_of_pos_of_nonneg hc (sq_nonneg u)
  have hs : √(c + u ^ 2) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  have h := ((hasDerivAt_id' u).mul (hasDerivAt_inv_sqrt_add_sq_pow hc 1 u)).div_const c
  simp only [pow_one] at h
  refine h.congr_deriv ?_
  have h2 : (√(c + u ^ 2))⁻¹ ^ 2 * (c + u ^ 2) = 1 := by
    rw [inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  rw [div_eq_iff hc.ne']
  simp only [Nat.cast_one, one_mul]
  linear_combination (-(√(c + u ^ 2))⁻¹) * h2

theorem continuous_inv_sqrt_add_sq (hc : 0 < c) : Continuous fun u : ℝ => (√(c + u ^ 2))⁻¹ :=
  (Real.continuous_sqrt.comp (by fun_prop)).inv₀ fun u =>
    (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg hc (sq_nonneg u))).ne'

theorem intervalIntegral_inv_sqrt_add_sq_cube (hc : 0 < c) (a b : ℝ) :
    ∫ u in a..b, (√(c + u ^ 2))⁻¹ ^ 3
      = b * (√(c + b ^ 2))⁻¹ / c - a * (√(c + a ^ 2))⁻¹ / c :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_mul_inv_sqrt_add_sq hc u)
    (((continuous_inv_sqrt_add_sq hc).pow 3).intervalIntegrable a b)

/-- `u/√(c + u²) → 1`. -/
theorem tendsto_mul_inv_sqrt_add_sq_atTop (c : ℝ) :
    Tendsto (fun u : ℝ => u * (√(c + u ^ 2))⁻¹) atTop (𝓝 1) := by
  have h : Tendsto (fun u : ℝ => (√(c * (u ^ 2)⁻¹ + 1))⁻¹) atTop (𝓝 (√(c * 0 + 1))⁻¹) :=
    ((((tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop.const_mul c).add_const 1).sqrt).inv₀
      (by simp)
  rw [mul_zero, zero_add, Real.sqrt_one, inv_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with u hu
  have he : c + u ^ 2 = u ^ 2 * (c * (u ^ 2)⁻¹ + 1) := by
    have := hu.ne'
    field_simp
  rw [he, Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu.le, mul_inv, mul_inv_cancel_left₀ hu.ne']

theorem tendsto_mul_inv_sqrt_add_sq_atBot (c : ℝ) :
    Tendsto (fun u : ℝ => u * (√(c + u ^ 2))⁻¹) atBot (𝓝 (-1)) := by
  refine ((tendsto_mul_inv_sqrt_add_sq_atTop c).comp tendsto_neg_atBot_atTop).neg.congr fun u => ?_
  simp only [Function.comp_apply, neg_sq, neg_mul, neg_neg]

theorem integrable_inv_sqrt_add_sq_cube (hc : 0 < c) :
    Integrable fun u : ℝ => (√(c + u ^ 2))⁻¹ ^ 3 := by
  refine integrable_of_intervalIntegral_norm_bounded (a := fun n : ℕ => -(n : ℝ))
    (b := fun n : ℕ => (n : ℝ)) (l := atTop) (2 / c)
    (fun n => ((continuous_inv_sqrt_add_sq hc).pow 3).integrableOn_Ioc)
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
    (Eventually.of_forall fun n => ?_)
  have h : ∀ u : ℝ, ‖(√(c + u ^ 2))⁻¹ ^ 3‖ = (√(c + u ^ 2))⁻¹ ^ 3 := fun u =>
    Real.norm_of_nonneg (by positivity)
  simp only [h]
  rw [intervalIntegral_inv_sqrt_add_sq_cube hc, neg_sq, neg_mul, neg_div, sub_neg_eq_add,
    ← two_mul, mul_div_assoc']
  refine div_le_div_of_nonneg_right (mul_le_of_le_one_right zero_le_two ?_) hc.le
  have hp : 0 < c + (n : ℝ) ^ 2 := add_pos_of_pos_of_nonneg hc (sq_nonneg _)
  rw [← div_eq_mul_inv, div_le_one (Real.sqrt_pos.2 hp)]
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left hc.le)

/-- `∫ du/√(c + u²)³ = 2/c` over the whole line. -/
theorem integral_inv_sqrt_add_sq_cube (hc : 0 < c) :
    ∫ u : ℝ, (√(c + u ^ 2))⁻¹ ^ 3 = 2 / c := by
  rw [integral_of_hasDerivAt_of_tendsto (hasDerivAt_mul_inv_sqrt_add_sq hc)
    (integrable_inv_sqrt_add_sq_cube hc) ((tendsto_mul_inv_sqrt_add_sq_atBot c).div_const c)
    ((tendsto_mul_inv_sqrt_add_sq_atTop c).div_const c)]
  ring

end PhysicsMath.Mathematics
