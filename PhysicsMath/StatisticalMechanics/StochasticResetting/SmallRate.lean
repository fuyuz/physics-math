module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PhysicsMath.StatisticalMechanics.StochasticResetting.RenewalFormula

/-!
# When do rare restarts help?

If the search time `T` has a finite second moment, the mean time with restarts of rate `r` is
`E T + r ((E T)² - E T²/2) + o(r)`. So a small rate of restarts shortens the search if the
coefficient of variation of `T` is larger than one, `Var T > (E T)²`, and lengthens it if it is
smaller. For an exponentially distributed search time restarts change nothing at any rate.

## Physical assumptions
Those of `RenewalFormula`.

## Main results
- `tendsto_meanResetTime_sub_div`: the first order in `r`
- `eventually_meanResetTime_lt`, `eventually_lt_meanResetTime`
- `meanResetTime_expMeasure`

## References
- A. Pal, S. Reuveni, *First passage under restart*, Phys. Rev. Lett. **118**, 030603 (2017)
- S. Reuveni, *Optimal stochastic restart renders fluctuations in first passage times universal*,
  Phys. Rev. Lett. **116**, 170601 (2016)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open Real (exp exp_pos exp_zero exp_add)
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.StochasticResetting

private theorem exp_neg_le_quadratic {x : ℝ} (hx : 0 ≤ x) : exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h := Real.quadratic_le_exp_of_nonneg hx
  have h1 : 0 < 1 + x + x ^ 2 / 2 := by positivity
  rw [Real.exp_neg]
  refine (inv_anti₀ h1 h).trans ((inv_le_iff_one_le_mul₀ h1).2 ?_)
  nlinarith [pow_nonneg hx 4]

private theorem tendsto_second_order {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun r => (exp (-(r * t)) - 1 + r * t) / r ^ 2) (𝓝[>] 0) (𝓝 (t ^ 2 / 2)) := by
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), |(-(r * t))| ≤ 1 := by
    have h : Tendsto (fun r : ℝ => |(-(r * t))|) (𝓝 0) (𝓝 |(-(0 * t))|) :=
      (by fun_prop : Continuous fun r : ℝ => |(-(r * t))|).tendsto 0
    rw [zero_mul, neg_zero, abs_zero] at h
    exact nhdsWithin_le_nhds (h.eventually_le_const one_pos)
  have h0 : Tendsto (fun r => (exp (-(r * t)) - 1 + r * t) / r ^ 2 - t ^ 2 / 2) (𝓝[>] 0)
      (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun r => r * t ^ 3) ?_ ?_
    · filter_upwards [hsmall, self_mem_nhdsWithin] with r hr1 hr0
      rw [mem_Ioi] at hr0
      have h := Real.exp_bound hr1 (n := 3) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      norm_num at h
      have e : (exp (-(r * t)) - 1 + r * t) / r ^ 2 - t ^ 2 / 2
          = (exp (-(r * t)) - (1 + -(r * t) + (r * t) ^ 2 / 2)) / r ^ 2 := by
        field_simp
        ring
      rw [e, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hr0 2), div_le_iff₀ (pow_pos hr0 2)]
      refine h.trans ?_
      rw [abs_of_nonneg hr0.le, abs_of_nonneg ht]
      have : 0 ≤ (r * t) ^ 3 := pow_nonneg (mul_nonneg hr0.le ht) 3
      linear_combination (7 / 9 : ℝ) * this
    · have h : Tendsto (fun r : ℝ => r * t ^ 3) (𝓝 0) (𝓝 (0 * t ^ 3)) :=
        (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at h
      exact h.mono_left nhdsWithin_le_nhds
  have h := h0.add_const (t ^ 2 / 2)
  simpa only [sub_add_cancel, zero_add] using h

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : ∀ᵐ t ∂μ, 0 ≤ t)
  (h2 : Integrable (fun t => t ^ 2) μ)
include hμ h2

/-- **The first order in the rate of restarts**:
`(m(r) - E T)/r → (E T)² - E T²/2`. -/
theorem tendsto_meanResetTime_sub_div :
    Tendsto (fun r => (meanResetTime μ r - ∫ t, t ∂μ) / r) (𝓝[>] 0)
      (𝓝 ((∫ t, t ∂μ) ^ 2 - (∫ t, t ^ 2 ∂μ) / 2)) := by
  set m1 : ℝ := ∫ t, t ∂μ with hm1
  have h1 : Integrable (fun t : ℝ => t) μ :=
    ((memLp_two_iff_integrable_sq (by fun_prop)).2 h2).integrable one_le_two
  set Q : ℝ → ℝ := fun r => ∫ t, (exp (-(r * t)) - 1 + r * t) / r ^ 2 ∂μ with hQ
  have hQlim : Tendsto Q (𝓝[>] 0) (𝓝 (∫ t, t ^ 2 / 2 ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => t ^ 2 / 2)
      (Eventually.of_forall fun r => (by fun_prop : Measurable _).aestronglyMeasurable) ?_
      (h2.div_const 2) (hμ.mono fun t ht => tendsto_second_order ht)
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [mem_Ioi] at hr
    filter_upwards [hμ] with t ht
    have hx : 0 ≤ r * t := mul_nonneg hr.le ht
    have hlow := Real.add_one_le_exp (-(r * t))
    have hup := exp_neg_le_quadratic hx
    rw [Real.norm_of_nonneg (div_nonneg (by linarith) (sq_nonneg _)),
      div_le_iff₀ (pow_pos hr 2)]
    linear_combination hup
  rw [integral_div] at hQlim
  have hL : ∀ r, 0 < r → searchLaplace μ r = 1 - r * m1 + r ^ 2 * Q r := fun r hr => by
    have hi := integrable_exp_neg_mul hμ hr.le
    have hj : Integrable (fun t => exp (-(r * t)) - 1) μ := hi.sub (integrable_const 1)
    have e : ∫ t, (exp (-(r * t)) - 1 + r * t) ∂μ = searchLaplace μ r - 1 + r * m1 := by
      rw [integral_add hj (h1.const_mul r), integral_sub hi (integrable_const _),
        integral_const_mul]
      simp [searchLaplace, hm1]
    rw [hQ]
    simp only [integral_div, e]
    field_simp
    ring
  have hr0 : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hLlim : Tendsto (searchLaplace μ) (𝓝[>] 0) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hr0.mul_const m1) |>.add
      ((hr0.pow 2).mul hQlim)
    rw [zero_mul, sub_zero, zero_pow two_ne_zero, zero_mul, add_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr using (hL r hr).symm
  have h := (((tendsto_const_nhds (x := m1 ^ 2)).sub ((hr0.mul_const m1).mul hQlim)).sub
    hQlim).div hLlim one_ne_zero
  rw [zero_mul, zero_mul, sub_zero, div_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [mem_Ioi] at hr
  have hL0 := (searchLaplace_pos hμ hr.le).ne'
  rw [Pi.div_apply, meanResetTime, div_sub' (mul_ne_zero hr.ne' hL0), div_div,
    div_eq_div_iff hL0 (mul_ne_zero (mul_ne_zero hr.ne' hL0) hr.ne'), hL r hr]
  ring

/-- **Restarts help** if the coefficient of variation of the search time is larger than one: then
every small enough rate gives a shorter mean time than no restarts. -/
theorem eventually_meanResetTime_lt
    (hcv : (∫ t, t ∂μ) ^ 2 < (∫ t, t ^ 2 ∂μ) - (∫ t, t ∂μ) ^ 2) :
    ∀ᶠ r in 𝓝[>] 0, meanResetTime μ r < ∫ t, t ∂μ := by
  filter_upwards [(tendsto_meanResetTime_sub_div hμ h2).eventually_lt_const
    (show _ < (0 : ℝ) by linarith), self_mem_nhdsWithin] with r h hr
  rw [div_lt_iff₀ hr, zero_mul, sub_neg] at h
  exact h

/-- **Rare restarts harm** if the coefficient of variation is smaller than one. -/
theorem eventually_lt_meanResetTime
    (hcv : (∫ t, t ^ 2 ∂μ) - (∫ t, t ∂μ) ^ 2 < (∫ t, t ∂μ) ^ 2) :
    ∀ᶠ r in 𝓝[>] 0, ∫ t, t ∂μ < meanResetTime μ r := by
  filter_upwards [(tendsto_meanResetTime_sub_div hμ h2).eventually_const_lt
    (show (0 : ℝ) < _ by linarith), self_mem_nhdsWithin] with r h hr
  rw [lt_div_iff₀ hr, zero_mul, sub_pos] at h
  exact h

omit [IsProbabilityMeasure μ] hμ h2

/-- The Laplace transform of the exponential distribution of rate `γ`. -/
theorem searchLaplace_expMeasure {γ s : ℝ} (hγ : 0 < γ) (hs : -γ < s) :
    searchLaplace (expMeasure γ) s = γ / (γ + s) := by
  have h : expMeasure γ = volume.withDensity (exponentialPDF γ) := rfl
  have hd : ∀ t, (exponentialPDF γ t).toReal • exp (-(s * t))
      = (Ici 0).indicator (fun t => γ * exp (-(γ + s) * t)) t := fun t => by
    rcases lt_or_ge t 0 with ht | ht
    · rw [exponentialPDF_of_neg ht, indicator_of_notMem (show t ∉ Ici 0 from not_le.2 ht),
        ENNReal.toReal_zero, zero_smul]
    · rw [exponentialPDF_of_nonneg ht, indicator_of_mem (show t ∈ Ici 0 from ht),
        ENNReal.toReal_ofReal (mul_nonneg hγ.le (exp_pos _).le), smul_eq_mul, mul_assoc, ← exp_add]
      ring_nf
  have hm : Measurable (exponentialPDF γ) := (measurable_exponentialPDFReal γ).ennreal_ofReal
  have hneg : -(γ + s) < 0 := by linarith
  rw [searchLaplace, h, integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [hd]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_const_mul,
    integral_exp_mul_Ioi hneg, mul_zero, exp_zero, neg_div_neg_eq, mul_one_div]

/-- **For an exponential search time restarts change nothing**: the mean is `1/γ` at every rate. -/
theorem meanResetTime_expMeasure {γ r : ℝ} (hγ : 0 < γ) (hr : 0 < r) :
    meanResetTime (expMeasure γ) r = 1 / γ := by
  rw [meanResetTime, searchLaplace_expMeasure hγ (by linarith)]
  have : γ + r ≠ 0 := (add_pos hγ hr).ne'
  have := hγ.ne'
  have := hr.ne'
  field_simp
  ring

end PhysicsMath.StatisticalMechanics.StochasticResetting
