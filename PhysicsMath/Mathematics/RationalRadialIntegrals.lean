module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The integrals `∫₀^∞ r² / (r² + a²)ⁿ dr` for `n = 2, 3, 4`

Pure analysis; no physical assumption is used.

## Main results
- `integral_sq_div_sq_add_sq_pow_two`: `π/(4a)`
- `integral_sq_div_sq_add_sq_pow_three`: `π/(16a³)`
- `integral_sq_div_sq_add_sq_pow_four`: `π/(32a⁵)`
-/

@[expose] public section

open MeasureTheory Set Filter Real
open scoped Topology

namespace PhysicsMath.Mathematics

variable {a : ℝ}

private theorem integral_Ioi_eq_of_antiderivative {F f : ℝ → ℝ} {m : ℝ}
    (hF : ∀ r, HasDerivAt F (f r) r) (hf : ∀ r, 0 ≤ f r) (h0 : F 0 = 0)
    (h : Tendsto F atTop (𝓝 m)) : IntegrableOn f (Ioi 0) ∧ ∫ r in Ioi (0 : ℝ), f r = m := by
  have hi := integrableOn_Ioi_deriv_of_nonneg' (a := 0) (fun r _ => hF r) (fun r _ => hf r) h
  refine ⟨hi, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ => hF r) hi h, h0, sub_zero]

private theorem tendsto_div_sq_add_sq (a : ℝ) :
    Tendsto (fun r : ℝ => r / (r ^ 2 + a ^ 2)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ tendsto_inv_atTop_zero
  · filter_upwards [eventually_gt_atTop 0] with r hr
    positivity
  · filter_upwards [eventually_gt_atTop 0] with r hr
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hr]
    nlinarith [sq_nonneg a]

private theorem tendsto_inv_sq_add_sq (a : ℝ) :
    Tendsto (fun r : ℝ => (r ^ 2 + a ^ 2)⁻¹) atTop (𝓝 0) :=
  (tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero)).inv_tendsto_atTop

private theorem tendsto_arctan_div (ha : 0 < a) :
    Tendsto (fun r : ℝ => arctan (r / a)) atTop (𝓝 (π / 2)) :=
  (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp
    (tendsto_id.atTop_div_const ha)

private theorem hasDerivAt_arctan_scaled (ha : 0 < a) (r : ℝ) :
    HasDerivAt (fun r : ℝ => arctan (r / a)) (a / (r ^ 2 + a ^ 2)) r := by
  refine (((hasDerivAt_id' r).div_const a).arctan).congr_deriv ?_
  have : 0 < r ^ 2 + a ^ 2 := by positivity
  field_simp
  ring

private theorem hasDerivAt_self_div_pow (ha : 0 < a) (n : ℕ) (r : ℝ) :
    HasDerivAt (fun r : ℝ => r / (r ^ 2 + a ^ 2) ^ (n + 1))
      (((r ^ 2 + a ^ 2) - 2 * (n + 1) * r ^ 2) / (r ^ 2 + a ^ 2) ^ (n + 2)) r := by
  have h0 : 0 < r ^ 2 + a ^ 2 := by positivity
  have h := (hasDerivAt_id' r).fun_div
    (((hasDerivAt_pow 2 r).add_const (a ^ 2)).fun_pow (n + 1)) (pow_ne_zero (n + 1) h0.ne')
  refine h.congr_deriv ?_
  rw [Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

/-- `∫₀^∞ r² / (r² + a²)^2 dr = π/(4a)` for `a > 0`. -/
theorem integral_sq_div_sq_add_sq_pow_two (ha : 0 < a) :
    IntegrableOn (fun r => r ^ 2 / (r ^ 2 + a ^ 2) ^ 2) (Ioi 0)
      ∧ ∫ r in Ioi (0 : ℝ), r ^ 2 / (r ^ 2 + a ^ 2) ^ 2 = π / (4 * a) := by
  refine integral_Ioi_eq_of_antiderivative
    (F := fun r => -(1 / 2) * (r / (r ^ 2 + a ^ 2) ^ (0 + 1)) + 1 / (2 * a) * arctan (r / a))
    (fun r => ?_) (fun r => by positivity) (by simp) ?_
  · have h := ((hasDerivAt_self_div_pow ha 0 r).const_mul (-(1 / 2))).add
      ((hasDerivAt_arctan_scaled ha r).const_mul (1 / (2 * a)))
    refine h.congr_deriv ?_
    have : 0 < r ^ 2 + a ^ 2 := by positivity
    push_cast
    field_simp
    ring
  · have h := ((tendsto_div_sq_add_sq a).const_mul (-(1 / 2))).add
      ((tendsto_arctan_div ha).const_mul (1 / (2 * a)))
    rw [show π / (4 * a) = -(1 / 2) * 0 + 1 / (2 * a) * (π / 2) by ring]
    simpa only [zero_add, pow_one] using h

/-- `∫₀^∞ r² / (r² + a²)^3 dr = π/(16a³)` for `a > 0`. -/
theorem integral_sq_div_sq_add_sq_pow_three (ha : 0 < a) :
    IntegrableOn (fun r => r ^ 2 / (r ^ 2 + a ^ 2) ^ 3) (Ioi 0)
      ∧ ∫ r in Ioi (0 : ℝ), r ^ 2 / (r ^ 2 + a ^ 2) ^ 3 = π / (16 * a ^ 3) := by
  refine integral_Ioi_eq_of_antiderivative
    (F := fun r => -(1 / 4) * (r / (r ^ 2 + a ^ 2) ^ (1 + 1))
      + 1 / (8 * a ^ 2) * (r / (r ^ 2 + a ^ 2) ^ (0 + 1)) + 1 / (8 * a ^ 3) * arctan (r / a))
    (fun r => ?_) (fun r => by positivity) (by simp) ?_
  · have h := (((hasDerivAt_self_div_pow ha 1 r).const_mul (-(1 / 4))).add
      ((hasDerivAt_self_div_pow ha 0 r).const_mul (1 / (8 * a ^ 2)))).add
      ((hasDerivAt_arctan_scaled ha r).const_mul (1 / (8 * a ^ 3)))
    refine h.congr_deriv ?_
    have : 0 < r ^ 2 + a ^ 2 := by positivity
    push_cast
    field_simp
    ring
  · have h2 : Tendsto (fun r : ℝ => r / (r ^ 2 + a ^ 2) ^ (1 + 1)) atTop (𝓝 0) := by
      have := (tendsto_div_sq_add_sq a).mul (tendsto_inv_sq_add_sq a)
      rw [mul_zero] at this
      refine this.congr fun r => ?_
      rw [← div_eq_mul_inv, div_div, ← sq]
    have h := ((h2.const_mul (-(1 / 4))).add
      ((tendsto_div_sq_add_sq a).const_mul (1 / (8 * a ^ 2)))).add
      ((tendsto_arctan_div ha).const_mul (1 / (8 * a ^ 3)))
    rw [show π / (16 * a ^ 3) = -(1 / 4) * 0 + 1 / (8 * a ^ 2) * 0 + 1 / (8 * a ^ 3) * (π / 2) by
      ring]
    simpa only [zero_add, pow_one] using h

/-- `∫₀^∞ r² / (r² + a²)^4 dr = π/(32a⁵)` for `a > 0`. -/
theorem integral_sq_div_sq_add_sq_pow_four (ha : 0 < a) :
    IntegrableOn (fun r => r ^ 2 / (r ^ 2 + a ^ 2) ^ 4) (Ioi 0)
      ∧ ∫ r in Ioi (0 : ℝ), r ^ 2 / (r ^ 2 + a ^ 2) ^ 4 = π / (32 * a ^ 5) := by
  refine integral_Ioi_eq_of_antiderivative
    (F := fun r => -(1 / 6) * (r / (r ^ 2 + a ^ 2) ^ (2 + 1))
      + 1 / (24 * a ^ 2) * (r / (r ^ 2 + a ^ 2) ^ (1 + 1))
      + 1 / (16 * a ^ 4) * (r / (r ^ 2 + a ^ 2) ^ (0 + 1)) + 1 / (16 * a ^ 5) * arctan (r / a))
    (fun r => ?_) (fun r => by positivity) (by simp) ?_
  · have h := ((((hasDerivAt_self_div_pow ha 2 r).const_mul (-(1 / 6))).add
      ((hasDerivAt_self_div_pow ha 1 r).const_mul (1 / (24 * a ^ 2)))).add
      ((hasDerivAt_self_div_pow ha 0 r).const_mul (1 / (16 * a ^ 4)))).add
      ((hasDerivAt_arctan_scaled ha r).const_mul (1 / (16 * a ^ 5)))
    refine h.congr_deriv ?_
    have : 0 < r ^ 2 + a ^ 2 := by positivity
    push_cast
    field_simp
    ring
  · have h2 : ∀ n : ℕ, Tendsto (fun r : ℝ => r / (r ^ 2 + a ^ 2) ^ (n + 1)) atTop (𝓝 0) := by
      intro n
      have := (tendsto_div_sq_add_sq a).mul ((tendsto_inv_sq_add_sq a).pow n)
      rw [zero_mul] at this
      refine this.congr fun r => ?_
      rw [inv_pow, ← div_eq_mul_inv, div_div, ← pow_succ']
    have h := ((((h2 2).const_mul (-(1 / 6))).add ((h2 1).const_mul (1 / (24 * a ^ 2)))).add
      ((h2 0).const_mul (1 / (16 * a ^ 4)))).add
      ((tendsto_arctan_div ha).const_mul (1 / (16 * a ^ 5)))
    rw [show π / (32 * a ^ 5) = -(1 / 6) * 0 + 1 / (24 * a ^ 2) * 0 + 1 / (16 * a ^ 4) * 0
      + 1 / (16 * a ^ 5) * (π / 2) by ring]
    exact h

end PhysicsMath.Mathematics
