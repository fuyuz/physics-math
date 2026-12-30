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
- `integral_inv_sq_segment`: Feynman's formula `1/(a b) = ∫₀¹ ds/(s a + (1-s) b)²`
- `tendsto_log_sq_div_sq`: `log(m²/M²) → ∞` for `M → 0+`
- `setIntegral_unitTriangle_rescale`: `y = u s`, `z = 1 - u`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open MeasureTheory Set Filter
open scoped Real Topology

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

/-- **Feynman's formula with two positive factors**, `∫₀¹ ds/(s a + (1-s) b)² = 1/(a b)`. -/
theorem integral_inv_sq_segment {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ s in (0 : ℝ)..1, (s * a + (1 - s) * b)⁻¹ ^ 2 = a⁻¹ * b⁻¹ := by
  have hpos : ∀ s ∈ uIcc (0 : ℝ) 1, 0 < s * a + (1 - s) * b := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    rcases hs.1.eq_or_lt with h0 | h0
    · rw [← h0]
      simpa using hb
    exact add_pos_of_pos_of_nonneg (mul_pos h0 ha) (mul_nonneg (sub_nonneg.2 hs.2) hb.le)
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s => s / (b * (s * a + (1 - s) * b)))
      ((s * a + (1 - s) * b)⁻¹ ^ 2) s := by
    intro s hs
    have h1 : HasDerivAt (fun s => s * a + (1 - s) * b) (a - b) s := by
      refine (((hasDerivAt_id s).mul_const a).add
        (((hasDerivAt_id s).const_sub 1).mul_const b)).congr_deriv ?_
      ring
    have hne := (hpos s hs).ne'
    refine ((hasDerivAt_id s).div (h1.const_mul b) (mul_ne_zero hb.ne' hne)).congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hc : ContinuousOn (fun s => (s * a + (1 - s) * b)⁻¹ ^ 2) (uIcc 0 1) :=
    (ContinuousOn.inv₀ (by fun_prop) fun s hs => (hpos s hs).ne').pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp only [one_mul, sub_self, zero_mul, add_zero, zero_div, sub_zero]
  rw [one_div, mul_inv, mul_comm]

/-- `log(m²/M²) → ∞` for `M → 0+`. -/
theorem tendsto_log_sq_div_sq {m : ℝ} (hm : 0 < m) :
    Tendsto (fun M => Real.log (m ^ 2 / M ^ 2)) (𝓝[>] 0) atTop := by
  have h : Tendsto (fun M : ℝ => m ^ 2 * (M⁻¹) ^ 2) (𝓝[>] 0) atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_inv_nhdsGT_zero).const_mul_atTop
      (pow_pos hm 2)
  refine (Real.tendsto_log_atTop.comp h).congr fun M => ?_
  simp only [Function.comp_apply, inv_pow, div_eq_mul_inv]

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
