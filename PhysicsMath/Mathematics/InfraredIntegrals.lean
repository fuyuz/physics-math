module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.Mathematics.FeynmanParameters

/-!
# Integrals with a small regulator

The integral of `u/(u² c + b)` over `[0, 1]`, which diverges logarithmically for `b → 0`, the
bound on the change if `b` is replaced by `(1 - u) b`, and the rescaling of the triangle
`y, z ≥ 0`, `y + z ≤ 1` that separates the corner `z = 1`. Pure mathematics; no physical
assumption is used.

## Main results
- `integral_div_sq_mul_add`: `∫₀¹ u/(u² c + b) du = log((c + b)/b)/(2c)`
- `abs_div_sub_div_le`
- `setIntegral_unitTriangle_rescale`: `y = u s`, `z = 1 - u`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open MeasureTheory Set
open scoped Real

/-- `∫₀¹ u/(u² c + b) du = log((c + b)/b)/(2c)`. -/
theorem integral_div_sq_mul_add {c b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    ∫ u in (0 : ℝ)..1, u / (u ^ 2 * c + b) = Real.log ((c + b) / b) / (2 * c) := by
  have hpos : ∀ u : ℝ, 0 < u ^ 2 * c + b := fun u =>
    add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hc.le) hb
  have hd : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun u => Real.log (u ^ 2 * c + b) / (2 * c))
      (u / (u ^ 2 * c + b)) u := by
    intro u _
    have h1 : HasDerivAt (fun u : ℝ => u ^ 2 * c + b) (2 * u * c) u := by
      refine (((hasDerivAt_id u).pow 2).mul_const c |>.add_const b).congr_deriv ?_
      simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    refine ((h1.log (hpos u).ne').div_const (2 * c)).congr_deriv ?_
    field_simp
  have hcont : Continuous fun u : ℝ => u / (u ^ 2 * c + b) :=
    continuous_id.div (by fun_prop) fun u => (hpos u).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _),
    Real.log_div (add_pos hc hb).ne' hb.ne']
  simp only [one_pow, one_mul, zero_pow two_ne_zero, zero_mul, zero_add]
  ring

/-- `u/(u² c + (1 - u) b)` differs from `u/(u² c + b)` by at most `1/c`. -/
theorem abs_div_sub_div_le {c b u : ℝ} (hc : 0 < c) (hb : 0 < b) (hu : u ∈ Ioc (0 : ℝ) 1) :
    |u / (u ^ 2 * c + (1 - u) * b) - u / (u ^ 2 * c + b)| ≤ c⁻¹ := by
  have hu0 := hu.1
  have h1u : 0 ≤ 1 - u := sub_nonneg.2 hu.2
  have huc : 0 < u ^ 2 * c := mul_pos (pow_pos hu0 2) hc
  have hD : 0 < u ^ 2 * c + (1 - u) * b := add_pos_of_pos_of_nonneg huc (mul_nonneg h1u hb.le)
  have hD' : 0 < u ^ 2 * c + b := add_pos huc hb
  have e : u / (u ^ 2 * c + (1 - u) * b) - u / (u ^ 2 * c + b)
      = u ^ 2 * b / ((u ^ 2 * c + (1 - u) * b) * (u ^ 2 * c + b)) := by
    rw [div_sub_div _ _ hD.ne' hD'.ne']
    ring
  rw [e, abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) hb.le) (mul_pos hD hD').le),
    inv_eq_one_div, div_le_div_iff₀ (mul_pos hD hD') hc, one_mul]
  have h := mul_le_mul (le_add_of_nonneg_right (mul_nonneg h1u hb.le) :
      u ^ 2 * c ≤ u ^ 2 * c + (1 - u) * b) (le_add_of_nonneg_left huc.le : b ≤ u ^ 2 * c + b)
    hb.le hD.le
  linear_combination h

/-- **Rescaling of the triangle** `y = u s`, `z = 1 - u`, with the Jacobian `u`. -/
theorem setIntegral_unitTriangle_rescale {h : ℝ × ℝ → ℝ} (hh : IntegrableOn h unitTriangle)
    (hg : IntegrableOn (fun p : ℝ × ℝ => p.2 * h (p.2 * p.1, 1 - p.2))
      (Ioc 0 1 ×ˢ Ioc 0 1)) :
    ∫ r in unitTriangle, h r
      = ∫ p in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1, p.2 * h (p.2 * p.1, 1 - p.2) := by
  have hg' : Integrable (fun p : ℝ × ℝ => p.2 * h (p.2 * p.1, 1 - p.2))
      ((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 1))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, integral_prod_symm _ hg',
    ← Measure.volume_eq_prod, setIntegral_unitTriangle hh]
  have e := intervalIntegral.integral_comp_sub_left
    (fun z => ∫ y in (0 : ℝ)..(1 - z), h (y, z)) (1 : ℝ) (a := 0) (b := 1)
  rw [sub_self, sub_zero] at e
  rw [← e, intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have e2 := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1)
    (f := fun y => h (y, 1 - u)) u
  rw [mul_zero, mul_one] at e2
  simp only [sub_sub_cancel]
  rw [← e2, ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul]

end PhysicsMath.Mathematics
