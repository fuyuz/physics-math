module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import PhysicsMath.StatisticalMechanics.StochasticResetting.SecondMoment

/-!
# At the best rate the fluctuations are universal

If the mean time of the search is minimal at the rate `r > 0` of restarts, then at this rate the
standard deviation of the total time equals its mean, `E T_r² = 2 (E T_r)²`, whatever the law of
the search time.

## Physical assumptions
Those of `RenewalFormula`.

## Main results
- `hasDerivAt_searchLaplace`
- `lintegral_resetTime_sq_of_isLocalMin`: **coefficient of variation one**

## References
- S. Reuveni, *Optimal stochastic restart renders fluctuations in first passage times universal*,
  Phys. Rev. Lett. **116**, 170601 (2016)
- A. Pal, S. Reuveni, *First passage under restart*, Phys. Rev. Lett. **118**, 030603 (2017)
-/

@[expose] public section

open MeasureTheory Set Filter Metric
open Real (exp exp_pos)

namespace PhysicsMath.StatisticalMechanics.StochasticResetting

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : ∀ᵐ t ∂μ, 0 ≤ t) {r : ℝ} (hr : 0 < r)
include hμ hr

/-- `L'(r) = -E[T e^{-rT}]` for `r > 0`. -/
theorem hasDerivAt_searchLaplace :
    HasDerivAt (searchLaplace μ) (-∫ t, t * exp (-(r * t)) ∂μ) r := by
  have hb : ∀ᵐ t ∂μ, ∀ x ∈ ball r (r / 2), ‖-(t * exp (-(x * t)))‖ ≤ 2 / r := by
    filter_upwards [hμ] with t ht x hx
    rw [mem_ball, Real.dist_eq] at hx
    have hx' : r / 2 ≤ x := by linarith [(abs_lt.1 hx).1]
    rw [norm_neg, Real.norm_of_nonneg (mul_nonneg ht (exp_pos _).le), Real.exp_neg,
      ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) hr]
    have h1 := Real.add_one_le_exp (x * t)
    have h2 := mul_le_mul_of_nonneg_right hx' ht
    linarith
  have hd : ∀ᵐ t ∂μ, ∀ x ∈ ball r (r / 2),
      HasDerivAt (fun x => exp (-(x * t))) (-(t * exp (-(x * t)))) x :=
    Eventually.of_forall fun t x _ => by
      refine ((hasDerivAt_id x).mul_const t).neg.exp.congr_deriv ?_
      simp only [Pi.neg_apply, id_eq]
      ring
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun x t => exp (-(x * t))) (F' := fun x t => -(t * exp (-(x * t)))) (x₀ := r)
    (bound := fun _ => 2 / r) (ball_mem_nhds r (half_pos hr))
    (Eventually.of_forall fun x => (by fun_prop : Measurable _).aestronglyMeasurable)
    (integrable_exp_neg_mul hμ hr.le) (by fun_prop : Measurable _).aestronglyMeasurable hb
    (integrable_const _) hd).2
  rwa [integral_neg] at h

/-- **Coefficient of variation one at the best rate**: if the mean time has a local minimum at the
rate `r > 0`, the second moment of the total time at this rate is twice the square of its mean. -/
theorem lintegral_resetTime_sq_of_isLocalMin (hmin : IsLocalMin (meanResetTime μ) r) :
    ∫⁻ ω, resetTime ω ^ 2 ∂resetMeasure μ r
      = 2 * (∫⁻ ω, resetTime ω ∂resetMeasure μ r) ^ 2 := by
  set L : ℝ := searchLaplace μ r with hLdef
  set B : ℝ := ∫ t, t * exp (-(r * t)) ∂μ with hB
  have hL0 : 0 < L := searchLaplace_pos hμ hr.le
  have hL1 : L ≤ 1 := searchLaplace_le_one hμ hr.le
  have hL := hasDerivAt_searchLaplace hμ hr
  have hm : HasDerivAt (meanResetTime μ) ((r * B - L * (1 - L)) / (r * L) ^ 2) r := by
    have h := (hL.const_sub 1).div ((hasDerivAt_id r).mul hL) (mul_pos hr hL0).ne'
    refine h.congr_deriv ?_
    simp only [id_eq, Pi.mul_apply, ← hB, ← hLdef]
    ring
  have hcrit : r * B = L * (1 - L) := by
    have h := hmin.hasDerivAt_eq_zero hm
    rw [div_eq_zero_iff] at h
    exact sub_eq_zero.1 (h.resolve_right (pow_ne_zero 2 (mul_pos hr hL0).ne'))
  have hM0 : 0 ≤ meanResetTime μ r := div_nonneg (sub_nonneg.2 hL1) (mul_pos hr hL0).le
  rw [lintegral_resetTime_sq hμ hr, lintegral_resetTime hμ hr, ← ENNReal.ofReal_pow hM0,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul two_pos.le]
  congr 1
  rw [meanResetTime, ← hLdef, ← hB, hcrit]
  have := hr.ne'
  have := hL0.ne'
  field_simp

end PhysicsMath.StatisticalMechanics.StochasticResetting
