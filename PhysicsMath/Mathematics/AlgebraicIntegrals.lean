module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Two elementary integrals

Integrals that control the behaviour of an integral near a point where a quadratic denominator
vanishes. Pure mathematics; no physical assumption is used.

## Main results
- `integral_div_sqrt_cube_le`: `∫₀^b δ / (δ + c x²)^(3/2) ≤ 1 / √c`, uniformly in `δ` and `b`
- `integral_inv_add`: `∫₀^b dx / (d + x) = log (d + b) - log d`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Real intervalIntegral

/-- `∫₀^b δ / (δ + c x²)^(3/2) ≤ 1 / √c`, uniformly in `δ > 0`. -/
theorem integral_div_sqrt_cube_le {δ c b : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hb : 0 ≤ b) :
    ∫ x in (0 : ℝ)..b, δ / √(δ + c * x ^ 2) ^ 3 ≤ (√c)⁻¹ := by
  have hpos : ∀ x : ℝ, 0 < δ + c * x ^ 2 := fun x => by positivity
  have hderiv : ∀ x : ℝ, HasDerivAt (fun x => x / √(δ + c * x ^ 2))
      (δ / √(δ + c * x ^ 2) ^ 3) x := by
    intro x
    have h := (((hasDerivAt_pow 2 x).const_mul c).const_add δ).sqrt (hpos x).ne'
    have hr : √(δ + c * x ^ 2) ≠ 0 := (sqrt_pos.mpr (hpos x)).ne'
    refine ((hasDerivAt_id x).div h hr).congr_deriv ?_
    have hsq : √(δ + c * x ^ 2) ^ 2 = δ + c * x ^ 2 := sq_sqrt (hpos x).le
    simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp
    linear_combination hsq
  have hcont : Continuous fun x : ℝ => δ / √(δ + c * x ^ 2) ^ 3 :=
    Continuous.div continuous_const (by fun_prop) fun x =>
      pow_ne_zero _ (sqrt_pos.mpr (hpos x)).ne'
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) (hcont.intervalIntegrable _ _),
    zero_div, sub_zero, div_le_iff₀ (sqrt_pos.mpr (hpos b)), inv_mul_eq_div,
    le_div_iff₀ (sqrt_pos.mpr hc)]
  have h : b * √c = √(c * b ^ 2) := by
    rw [sqrt_mul hc.le, sqrt_sq hb, mul_comm]
  rw [h]
  exact sqrt_le_sqrt (le_add_of_nonneg_left hδ.le)

/-- `∫₀^b dx / (d + x) = log (d + b) - log d`. -/
theorem integral_inv_add {d b : ℝ} (hd : 0 < d) (hb : 0 ≤ b) :
    ∫ x in (0 : ℝ)..b, (d + x)⁻¹ = log (d + b) - log d := by
  have hdb : 0 < d + b := add_pos_of_pos_of_nonneg hd hb
  rw [integral_comp_add_left (fun x => x⁻¹), add_zero, integral_inv_of_pos hd hdb,
    log_div hdb.ne' hd.ne']

end PhysicsMath.Mathematics
