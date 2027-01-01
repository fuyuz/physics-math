module

public import PhysicsMath.Mathematics.ExponentialDistribution
public import PhysicsMath.Mathematics.InfinitePiCons

/-!
# Stochastic resetting: the time of a search with restarts

A search takes a random time `T` with the law `μ`. It is restarted from the beginning at random
times of rate `r > 0`: in round `k` the search would take `T_k`, and the restart comes after the
time `R_k`, exponentially distributed and independent of `T_k`. The rounds are independent. The
search ends in the first round with `T_k ≤ R_k`, and the total time is the sum of `min T_k R_k` up
to this round.

With the Laplace transform `L(r) = E e^{-rT}` the mean total time is `(1 - L(r)) / (r L(r))`. It is
finite for every `r > 0`, also if the mean of `T` is infinite (`SecondMoment.lean` has the second
moment).

## Physical assumptions
The law of the search time and the restarts at a constant rate are inputs: the search is a black box
that does not remember anything across a restart.

## Main definitions
- `searchLaplace`: `L(s)`
- `meanResetTime`: `(1 - L(r)) / (r L(r))`
- `resetMeasure`, `resetTime`: the construction of the search with restarts

## Main results
- `ae_exists_success`: the search ends
- `lintegral_resetTime`: **the renewal formula**

## References
- M. Luby, A. Sinclair, D. Zuckerman, *Optimal speedup of Las Vegas algorithms*, Inf. Process. Lett.
  **47**, 173 (1993)
- A. Pal, S. Reuveni, *First passage under restart*, Phys. Rev. Lett. **118**, 030603 (2017)
- M. R. Evans, S. N. Majumdar, G. Schehr, *Stochastic resetting and applications*, J. Phys. A
  **53**, 193001 (2020)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter PhysicsMath.Mathematics
open Real (exp exp_pos exp_zero exp_add)
open scoped ENNReal Topology

namespace PhysicsMath.StatisticalMechanics.StochasticResetting

/-- The Laplace transform `L(s) = E e^{-sT}` of the law `μ` of the search time. -/
noncomputable def searchLaplace (μ : Measure ℝ) (s : ℝ) : ℝ := ∫ t, exp (-(s * t)) ∂μ

/-- The mean time `(1 - L(r)) / (r L(r))` of the search with restarts of rate `r > 0`; that it is
the mean of `resetTime` is `lintegral_resetTime`. -/
noncomputable def meanResetTime (μ : Measure ℝ) (r : ℝ) : ℝ :=
  (1 - searchLaplace μ r) / (r * searchLaplace μ r)

/-- The law of the rounds: independent pairs of a search time with the law `μ` and a restart time
that is exponentially distributed with the rate `r`. -/
noncomputable def resetMeasure (μ : Measure ℝ) (r : ℝ) : Measure (ℕ → ℝ × ℝ) :=
  Measure.infinitePi fun _ => μ.prod (expMeasure r)

/-- The duration `min T R` of one round. -/
noncomputable def resetRoundTime (a : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (min a.1 a.2)

/-- `1` if the round is interrupted (`R < T`), else `0`. -/
noncomputable def resetFailed (a : ℝ × ℝ) : ℝ≥0∞ := if a.2 < a.1 then 1 else 0

/-- The time of round `k` if the search reaches it, that is, if all earlier rounds were
interrupted; else `0`. -/
noncomputable def resetContribution (k : ℕ) (ω : ℕ → ℝ × ℝ) : ℝ≥0∞ :=
  (∏ j ∈ Finset.range k, resetFailed (ω j)) * resetRoundTime (ω k)

/-- **The total time of the search with restarts**: the sum of the durations of all rounds up to
the first one that is not interrupted. Round `k` contributes if every earlier round `j` had
`R_j < T_j`. -/
noncomputable def resetTime (ω : ℕ → ℝ × ℝ) : ℝ≥0∞ :=
  ∑' k, (∏ j ∈ Finset.range k, if (ω j).2 < (ω j).1 then 1 else 0)
    * ENNReal.ofReal (min (ω k).1 (ω k).2)

/-- The total time as the sum of the contributions of the rounds. -/
theorem resetTime_eq_tsum (ω : ℕ → ℝ × ℝ) : resetTime ω = ∑' k, resetContribution k ω := by
  simp only [resetTime, resetContribution, resetFailed, resetRoundTime]

/-- The duration of a round is measurable. -/
theorem measurable_resetRoundTime : Measurable resetRoundTime :=
  (measurable_fst.min measurable_snd).ennreal_ofReal

/-- The indicator of an interrupted round is measurable. -/
theorem measurable_resetFailed : Measurable resetFailed :=
  Measurable.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const
    measurable_const

/-- The contribution of a round is measurable. -/
theorem measurable_resetContribution (k : ℕ) : Measurable (resetContribution k) :=
  (Finset.measurable_prod _ fun j _ => measurable_resetFailed.comp (measurable_pi_apply j)).mul
    (measurable_resetRoundTime.comp (measurable_pi_apply k))

/-- Round `k + 1` counts if the first one is interrupted and round `k` counts afterwards. -/
theorem resetContribution_succ (k : ℕ) (ω : ℕ → ℝ × ℝ) :
    resetContribution (k + 1) ω = resetFailed (ω 0) * resetContribution k (fun n => ω (n + 1)) := by
  rw [resetContribution, resetContribution, Finset.prod_range_succ', mul_comm _ (resetFailed _),
    mul_assoc]

/-! ### The law of the search time -/

section Law

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : ∀ᵐ t ∂μ, 0 ≤ t) {r : ℝ}
include hμ

/-- `e^{-st}` is integrable for `s ≥ 0`. -/
theorem integrable_exp_neg_mul {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun t => exp (-(s * t))) μ := by
  refine (integrable_const (1 : ℝ)).mono'
    (by fun_prop : Continuous fun t => exp (-(s * t))).aestronglyMeasurable ?_
  filter_upwards [hμ] with t ht
  rw [Real.norm_of_nonneg (exp_pos _).le, Real.exp_le_one_iff]
  exact neg_nonpos.2 (mul_nonneg hs ht)

/-- The Laplace transform is positive. -/
theorem searchLaplace_pos {s : ℝ} (hs : 0 ≤ s) : 0 < searchLaplace μ s :=
  integral_exp_pos (integrable_exp_neg_mul hμ hs)

/-- The Laplace transform is at most `1`. -/
theorem searchLaplace_le_one {s : ℝ} (hs : 0 ≤ s) : searchLaplace μ s ≤ 1 := by
  refine (integral_mono_ae (integrable_exp_neg_mul hμ hs) (integrable_const (1 : ℝ)) ?_).trans_eq
    (by simp)
  filter_upwards [hμ] with t ht
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hs ht))

/-- `t e^{-st}` is integrable for `s > 0`, whatever the law. -/
theorem integrable_mul_exp_neg_mul {s : ℝ} (hs : 0 < s) :
    Integrable (fun t => t * exp (-(s * t))) μ := by
  refine (integrable_const (1 / s)).mono'
    (by fun_prop : Continuous fun t => t * exp (-(s * t))).aestronglyMeasurable ?_
  filter_upwards [hμ] with t ht
  rw [Real.norm_of_nonneg (mul_nonneg ht (exp_pos _).le), Real.exp_neg, ← div_eq_mul_inv,
    div_le_div_iff₀ (exp_pos _) hs, one_mul]
  linarith [Real.add_one_le_exp (s * t)]

variable (hr : 0 < r)
include hr

omit [IsProbabilityMeasure μ] in
/-- An integral over one round, done first over the restart time. -/
theorem lintegral_round {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) {h : ℝ → ℝ}
    (hh : Integrable h μ) (h0 : ∀ t, 0 ≤ t → 0 ≤ h t)
    (hin : ∀ t, 0 ≤ t → ∫⁻ y, F (t, y) ∂expMeasure r = ENNReal.ofReal (h t)) :
    ∫⁻ a, F a ∂μ.prod (expMeasure r) = ENNReal.ofReal (∫ t, h t ∂μ) := by
  have := isProbabilityMeasure_expMeasure hr
  rw [lintegral_prod _ hF.aemeasurable, ofReal_integral_eq_lintegral_ofReal hh
    (hμ.mono h0)]
  exact lintegral_congr_ae (hμ.mono hin)

/-- `P(R < T) = 1 - L(r)`: the probability that a round is interrupted. -/
theorem lintegral_resetFailed :
    ∫⁻ a, resetFailed a ∂μ.prod (expMeasure r) = ENNReal.ofReal (1 - searchLaplace μ r) := by
  have hi := integrable_exp_neg_mul hμ hr.le
  rw [lintegral_round hμ hr measurable_resetFailed (h := fun t => 1 - exp (-(r * t)))
    ((integrable_const 1).sub hi)
    (fun t ht => sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hr.le ht))))
    fun t ht => ?_, integral_sub (integrable_const _) hi]
  · simp [searchLaplace]
  rw [← integral_rate_mul_exp_zero, ← lintegral_expMeasure_ite hr continuous_const
    (fun _ _ => zero_le_one) ht]
  simp only [resetFailed, ENNReal.ofReal_one]

/-- `E min(T, R) = (1 - L(r))/r`. -/
theorem lintegral_resetRoundTime :
    ∫⁻ a, resetRoundTime a ∂μ.prod (expMeasure r)
      = ENNReal.ofReal ((1 - searchLaplace μ r) / r) := by
  have hi := integrable_exp_neg_mul hμ hr.le
  rw [lintegral_round hμ hr measurable_resetRoundTime (h := fun t => (1 - exp (-(r * t))) / r)
    (((integrable_const 1).sub hi).div_const r)
    (fun t ht => div_nonneg (sub_nonneg.2
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hr.le ht)))) hr.le) fun t ht => ?_,
    integral_div, integral_sub (integrable_const _) hi]
  · simp [searchLaplace]
  simp only [resetRoundTime]
  rw [lintegral_expMeasure_min hr (g := fun s => s) continuous_id (fun _ h => h) ht,
    integral_rate_mul_exp_one]
  congr 1
  field_simp
  ring

/-! ### The total time -/

omit hμ in
/-- The law of one round is a probability measure. -/
theorem isProbabilityMeasure_round : IsProbabilityMeasure (μ.prod (expMeasure r)) := by
  have := isProbabilityMeasure_expMeasure hr
  infer_instance

omit hμ in
/-- The first round is independent of all later ones. -/
theorem lintegral_resetFailed_mul_tail {G : (ℕ → ℝ × ℝ) → ℝ≥0∞} (hG : Measurable G)
    {φ : ℝ × ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ ω, φ (ω 0) * G (fun n => ω (n + 1)) ∂resetMeasure μ r
      = (∫⁻ a, φ a ∂μ.prod (expMeasure r)) * ∫⁻ ω, G ω ∂resetMeasure μ r := by
  have := isProbabilityMeasure_round (μ := μ) hr
  rw [resetMeasure, lintegral_infinitePi_nat_cons (μ.prod (expMeasure r))
    (F := fun z => φ z.1 * G z.2) ((hφ.comp measurable_fst).mul (hG.comp measurable_snd)),
    ← lintegral_mul_const _ hφ]
  exact lintegral_congr fun a => by simp only [lintegral_const_mul _ hG]

omit hμ in
/-- The integral of a function of the first round. -/
theorem lintegral_first {φ : ℝ × ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ ω, φ (ω 0) ∂resetMeasure μ r = ∫⁻ a, φ a ∂μ.prod (expMeasure r) := by
  have := isProbabilityMeasure_round (μ := μ) hr
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => μ.prod (expMeasure r)) 0).lintegral_comp
    hφ

/-- The mean contribution of round `k`. -/
theorem lintegral_resetContribution (k : ℕ) :
    ∫⁻ ω, resetContribution k ω ∂resetMeasure μ r
      = ENNReal.ofReal (1 - searchLaplace μ r) ^ k
        * ENNReal.ofReal ((1 - searchLaplace μ r) / r) := by
  induction k with
  | zero =>
    simp only [resetContribution, Finset.range_zero, Finset.prod_empty, one_mul, pow_zero]
    rw [lintegral_first (μ := μ) hr measurable_resetRoundTime, lintegral_resetRoundTime hμ hr]
  | succ k ih =>
    simp only [resetContribution_succ]
    rw [lintegral_resetFailed_mul_tail (μ := μ) hr (measurable_resetContribution k)
      measurable_resetFailed,
      lintegral_resetFailed hμ hr, ih, pow_succ', mul_assoc]

/-- The geometric series over the rounds. -/
theorem tsum_pow_failed :
    (∑' k, ENNReal.ofReal (1 - searchLaplace μ r) ^ k)
        * ENNReal.ofReal ((1 - searchLaplace μ r) / r)
      = ENNReal.ofReal ((1 - searchLaplace μ r) / (r * searchLaplace μ r)) := by
  have hL := searchLaplace_pos hμ hr.le
  have hL1 := searchLaplace_le_one hμ hr.le
  rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (sub_nonneg.2 hL1),
    sub_sub_cancel, ← ENNReal.ofReal_inv_of_pos hL, ← ENNReal.ofReal_mul (inv_nonneg.2 hL.le)]
  congr 1
  field_simp

/-- **The renewal formula**: the mean time of the search with restarts of rate `r` is
`(1 - L(r)) / (r L(r))`. -/
theorem lintegral_resetTime :
    ∫⁻ ω, resetTime ω ∂resetMeasure μ r = ENNReal.ofReal (meanResetTime μ r) := by
  unfold meanResetTime
  simp only [resetTime_eq_tsum]
  rw [lintegral_tsum fun k => (measurable_resetContribution k).aemeasurable]
  simp only [lintegral_resetContribution hμ hr, ENNReal.tsum_mul_right]
  exact tsum_pow_failed hμ hr

/-- **The search ends**: almost surely some round is not interrupted. -/
theorem ae_exists_success : ∀ᵐ ω ∂resetMeasure μ r, ∃ k, (ω k).1 ≤ (ω k).2 := by
  have hmeas : ∀ k, Measurable fun ω : ℕ → ℝ × ℝ => ∏ j ∈ Finset.range k, resetFailed (ω j) :=
    fun k => Finset.measurable_prod _ fun j _ => measurable_resetFailed.comp (measurable_pi_apply j)
  have hint : ∀ k, ∫⁻ ω, ∏ j ∈ Finset.range k, resetFailed (ω j) ∂resetMeasure μ r
      = ENNReal.ofReal (1 - searchLaplace μ r) ^ k := fun k => by
    induction k with
    | zero =>
      have := isProbabilityMeasure_round (μ := μ) hr
      simp [resetMeasure]
    | succ k ih =>
      simp only [Finset.prod_range_succ' _ k, mul_comm _ (resetFailed _)]
      rw [lintegral_resetFailed_mul_tail (μ := μ) hr (hmeas k) measurable_resetFailed,
        lintegral_resetFailed hμ hr,
        ih, pow_succ']
  have hfin : ∫⁻ ω, ∑' k, ∏ j ∈ Finset.range k, resetFailed (ω j) ∂resetMeasure μ r ≠ ∞ := by
    rw [lintegral_tsum fun k => (hmeas k).aemeasurable]
    simp only [hint, ENNReal.tsum_geometric]
    refine ENNReal.inv_ne_top.2 (tsub_pos_iff_lt.2 ?_).ne'
    rw [ENNReal.ofReal_lt_one]
    linarith [searchLaplace_pos hμ hr.le]
  filter_upwards [ae_lt_top (Measurable.tsum hmeas) hfin] with ω hω
  by_contra h
  push Not at h
  have e : ∀ k, ∏ j ∈ Finset.range k, resetFailed (ω j) = 1 := fun k =>
    Finset.prod_eq_one fun j _ => ite_eq_left (h j)
  simp only [e, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero, lt_self_iff_false] at hω

end Law

end PhysicsMath.StatisticalMechanics.StochasticResetting
