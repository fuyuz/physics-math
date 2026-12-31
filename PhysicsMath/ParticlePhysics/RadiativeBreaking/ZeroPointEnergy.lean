module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.RadialIntegralFour

/-!
# The energy of the zero-point motion with a cutoff

A field of mass `M` shifts the energy density of the vacuum, after the rotation to imaginary time,
by `½ ∫ d⁴k/(2π)⁴ ln(1 + M²/k²)` per degree of freedom (measured from the massless field). With a
cutoff `|k| < Λ` this is exactly
`(Λ⁴ ln(1 + M²/Λ²) + M² Λ² - M⁴ ln(1 + Λ²/M²))/(64π²)`, and for `Λ → ∞` it is
`M² Λ²/(32π²) + (M⁴/(64π²)) (ln(M²/Λ²) - ½) + o(1)`. The terms that grow with `Λ` are
polynomials of the mass squared, up to the logarithm: they are absorbed in the constants of the
potential.

## Physical assumptions
The formula of one loop for the energy of the vacuum, with a sharp cutoff of the momentum in
Euclidean space, is an **input**.

## Main definitions
- `zeroPointEnergy M Λ`

## Main results
- `zeroPointEnergy_eq`
- `tendsto_zeroPointEnergy_sub`

## Not covered
The derivation from the fields; other regulators; fields with spin, which only change the number
of degrees of freedom and the sign; higher loops.

## References
- S. Coleman, E. Weinberg, *Radiative Corrections as the Origin of Spontaneous Symmetry
  Breaking*, Phys. Rev. D **7**, 1888 (1973), doi 10.1103/PhysRevD.7.1888
-/

@[expose] public section

open Real Set Filter MeasureTheory PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.ParticlePhysics.RadiativeBreaking

variable {M Λ : ℝ}

/-- `½ ∫_{|k| < Λ} d⁴k/(2π)⁴ ln(1 + M²/k²)`. -/
noncomputable def zeroPointEnergy (M Λ : ℝ) : ℝ :=
  1 / 2 * (∫ k in {k : Fin 4 → ℝ | radius k < Λ}, log (1 + M ^ 2 / radius k ^ 2))
    / (2 * π) ^ 4

/-- The primitive of `r³ ln(1 + M²/r²)`. -/
private noncomputable def primitive (M r : ℝ) : ℝ :=
  ((r ^ 4 - M ^ 4) * log (r ^ 2 + M ^ 2) - r ^ 2 * (r ^ 2 * log (r ^ 2)) + M ^ 2 * r ^ 2) / 4

private theorem continuous_primitive (hM : M ≠ 0) : Continuous (primitive M) := by
  have h1 : Continuous fun r : ℝ => log (r ^ 2 + M ^ 2) :=
    ((continuous_id.pow 2).add continuous_const).log fun r =>
      (add_pos_of_nonneg_of_pos (sq_nonneg r) (pow_two_pos_of_ne_zero hM)).ne'
  have h2 : Continuous fun r : ℝ => r ^ 2 * log (r ^ 2) :=
    continuous_mul_log.comp (continuous_pow 2)
  unfold primitive
  fun_prop

private theorem hasDerivAt_primitive (hM : M ≠ 0) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (primitive M) (r ^ 3 * log (1 + M ^ 2 / r ^ 2)) r := by
  have h1 : r ^ 2 + M ^ 2 ≠ 0 := by positivity
  have h2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  have hl : log (1 + M ^ 2 / r ^ 2) = log (r ^ 2 + M ^ 2) - log (r ^ 2) := by
    rw [← log_div h1 h2, add_div, div_self h2]
  have hA := (hasDerivAt_pow 4 r).sub_const (M ^ 4)
  have hB := ((hasDerivAt_pow 2 r).add_const (M ^ 2)).log h1
  have hC := (hasDerivAt_pow 2 r).mul ((hasDerivAt_pow 2 r).mul ((hasDerivAt_pow 2 r).log h2))
  have h := (((hA.mul hB).sub hC).add ((hasDerivAt_pow 2 r).const_mul (M ^ 2))).div_const 4
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [hl]
  have := hr.ne'
  push_cast
  field_simp
  ring

/-- **The integral with a cutoff**, exactly. -/
theorem zeroPointEnergy_eq (hM : M ≠ 0) (hΛ : 0 < Λ) :
    zeroPointEnergy M Λ = (Λ ^ 4 * log (1 + M ^ 2 / Λ ^ 2) + M ^ 2 * Λ ^ 2
      - M ^ 4 * log (1 + Λ ^ 2 / M ^ 2)) / (64 * π ^ 2) := by
  have hball : ∫ k in {k : Fin 4 → ℝ | radius k < Λ}, log (1 + M ^ 2 / radius k ^ 2)
      = ∫ k : Fin 4 → ℝ, (Iio Λ).indicator (fun r => log (1 + M ^ 2 / r ^ 2)) (radius k) := by
    rw [← integral_indicator (s := {k : Fin 4 → ℝ | radius k < Λ})
      (measurableSet_lt continuous_radius.measurable measurable_const)]
    rfl
  have h3 : (fun r : ℝ => r ^ 3 • (Iio Λ).indicator (fun r => log (1 + M ^ 2 / r ^ 2)) r)
      = (Iio Λ).indicator fun r => r ^ 3 * log (1 + M ^ 2 / r ^ 2) := by
    funext r
    by_cases hr : r ∈ Iio Λ
    · rw [indicator_of_mem hr, indicator_of_mem hr, smul_eq_mul]
    · rw [indicator_of_notMem hr, indicator_of_notMem hr, smul_zero]
  have hint : ∫ r in (0 : ℝ)..Λ, r ^ 3 * log (1 + M ^ 2 / r ^ 2)
      = primitive M Λ - primitive M 0 := by
    have hc := (continuous_primitive hM).continuousOn (s := Icc 0 Λ)
    have hd : ∀ r ∈ Ioo 0 Λ, HasDerivAt (primitive M) (r ^ 3 * log (1 + M ^ 2 / r ^ 2)) r :=
      fun r hr => hasDerivAt_primitive hM hr.1
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hΛ.le hc hd ?_
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hΛ.le]
    refine intervalIntegral.integrableOn_deriv_of_nonneg hc hd fun r hr => ?_
    exact mul_nonneg (pow_nonneg hr.1.le 3)
      (log_nonneg (le_add_of_nonneg_right (div_nonneg (sq_nonneg M) (sq_nonneg r))))
  have hrad : ∫ k in {k : Fin 4 → ℝ | radius k < Λ}, log (1 + M ^ 2 / radius k ^ 2)
      = 2 * π ^ 2 * (primitive M Λ - primitive M 0) := by
    rw [hball, integral_comp_radius_fin_four, h3, integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi, smul_eq_mul,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hΛ.le, hint]
  have hΛ2 : Λ ^ 2 ≠ 0 := pow_ne_zero 2 hΛ.ne'
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM
  have hs : Λ ^ 2 + M ^ 2 ≠ 0 := by positivity
  have hl1 : log (1 + M ^ 2 / Λ ^ 2) = log (Λ ^ 2 + M ^ 2) - log (Λ ^ 2) := by
    rw [← log_div hs hΛ2, add_div, div_self hΛ2]
  have hl2 : log (1 + Λ ^ 2 / M ^ 2) = log (Λ ^ 2 + M ^ 2) - log (M ^ 2) := by
    rw [← log_div hs hM2, add_div, div_self hM2, add_comm]
  have h0 : primitive M 0 = -(M ^ 4 * log (M ^ 2)) / 4 := by
    simp [primitive]
  rw [zeroPointEnergy, hrad, h0, hl1, hl2, primitive]
  have := pi_ne_zero
  field_simp
  ring

private theorem tendsto_log_one_add_taylor :
    Tendsto (fun x => (log (1 + x) - x + x ^ 2 / 2) / x ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hb : Tendsto (fun x : ℝ => x / (1 - x)) (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt (fun x : ℝ => x / (1 - x)) 0 :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by norm_num)
    have h' := h.tendsto
    rw [zero_div] at h'
    exact tendsto_nhdsWithin_of_tendsto_nhds h'
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
  have h := abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg, abs_of_pos hx.1]; exact hx.2) 2
  have hs : (∑ i ∈ Finset.range 2, (-x) ^ (i + 1) / ((i : ℝ) + 1)) + log (1 - -x)
      = log (1 + x) - x + x ^ 2 / 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, sub_neg_eq_add]
    push_cast
    ring
  rw [hs, abs_neg, abs_of_pos hx.1] at h
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hx.1 2), div_le_iff₀ (pow_pos hx.1 2)]
  refine h.trans_eq ?_
  ring

/-- **The behaviour for a large cutoff**:
`M² Λ²/(32π²) + (M⁴/(64π²)) (ln(M²/Λ²) - ½) + o(1)`. -/
theorem tendsto_zeroPointEnergy_sub (hM : M ≠ 0) :
    Tendsto (fun Λ => zeroPointEnergy M Λ - (M ^ 2 * Λ ^ 2 / (32 * π ^ 2)
      + M ^ 4 / (64 * π ^ 2) * (log (M ^ 2 / Λ ^ 2) - 1 / 2))) atTop (𝓝 0) := by
  have hM2 : 0 < M ^ 2 := pow_two_pos_of_ne_zero hM
  have hx : Tendsto (fun Λ : ℝ => M ^ 2 / Λ ^ 2) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop two_ne_zero), ?_⟩
    filter_upwards [eventually_gt_atTop 0] with Λ hΛ
    exact div_pos hM2 (pow_pos hΛ 2)
  have h1 := tendsto_log_one_add_taylor.comp hx
  have h2 : Tendsto (fun Λ : ℝ => log (1 + M ^ 2 / Λ ^ 2)) atTop (𝓝 0) := by
    have h := ((tendsto_nhds_of_tendsto_nhdsWithin hx).const_add 1).log (by norm_num)
    rwa [add_zero, log_one] at h
  have h3 := ((h1.sub h2).const_mul (M ^ 4)).div_const (64 * π ^ 2)
  rw [sub_zero, mul_zero, zero_div] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with Λ hΛ
  have hΛ2 : Λ ^ 2 ≠ 0 := pow_ne_zero 2 hΛ.ne'
  have hl : log (1 + Λ ^ 2 / M ^ 2) = log (1 + M ^ 2 / Λ ^ 2) - log (M ^ 2 / Λ ^ 2) := by
    have h4 : 1 + Λ ^ 2 / M ^ 2 = (1 + M ^ 2 / Λ ^ 2) / (M ^ 2 / Λ ^ 2) := by
      field_simp
      ring
    rw [h4, log_div (by positivity) (div_ne_zero hM2.ne' hΛ2)]
  rw [zeroPointEnergy_eq hM hΛ, hl, Function.comp_apply]
  have := pi_ne_zero
  have := hΛ.ne'
  field_simp
  ring

end PhysicsMath.ParticlePhysics.RadiativeBreaking
