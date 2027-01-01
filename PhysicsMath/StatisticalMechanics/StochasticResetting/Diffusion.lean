module

public import PhysicsMath.Mathematics.BoundedHalfLineSolution
public import PhysicsMath.Mathematics.ExpSubOneDivSq
public import PhysicsMath.StatisticalMechanics.StochasticResetting.RenewalFormula

/-!
# Diffusion with resetting to its start

A particle with the diffusion coefficient `D` starts at `x₀ > 0`, is put back to `x₀` at the rate
`r`, and is searched for a target at `0`. The mean time `m x` to reach the target from `x` solves
the backward equation `D m'' - r m + r m(x₀) = -1` with `m 0 = 0`. It has exactly one bounded
solution, and `m(x₀) = (e^{√(r/D) x₀} - 1)/r`. The mean diverges without restarts and for very
frequent ones, and there is exactly one best rate, `√(r/D) x₀ = z*` with `z*/2 = 1 - e^{-z*}`.

## Physical assumptions
The backward equation for the mean first passage time of a diffusion with resetting is the input
(`IsResetMeanTime`); it is not derived from trajectories here. The agreement with the renewal
formula uses that `e^{-√(s/D) x₀}` is the Laplace transform of the first passage time of the
diffusion without resetting, which is also an input, as a hypothesis on the law.

## Main definitions
- `IsResetMeanTime`, `resetMeanTime`

## Main results
- `eqOn_of_isResetMeanTime`, `isResetMeanTime_solution`
- `tendsto_resetMeanTime_zero`, `tendsto_resetMeanTime_atTop`
- `exists_optimal_resetting`
- `lintegral_resetTime_of_laplace_eq`

## References
- M. R. Evans, S. N. Majumdar, *Diffusion with stochastic resetting*, Phys. Rev. Lett. **106**,
  160601 (2011)
- M. R. Evans, S. N. Majumdar, *Diffusion with optimal resetting*, J. Phys. A **44**, 435001 (2011)
-/

@[expose] public section

open Real Set Filter MeasureTheory PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.StochasticResetting

variable {D r x₀ : ℝ} {m m' : ℝ → ℝ}

/-- `m` is a bounded solution on the half line of the equation for the mean time to reach the
target, with the derivative `m'`. -/
structure IsResetMeanTime (D r x₀ : ℝ) (m m' : ℝ → ℝ) : Prop where
  /-- At the target no time is needed. -/
  zero : m 0 = 0
  /-- `m` is continuous up to the target. -/
  continuousOn : ContinuousOn m (Ici 0)
  /-- So is its derivative. -/
  continuousOn_deriv : ContinuousOn m' (Ici 0)
  /-- `m'` is the derivative of `m`. -/
  hasDerivAt : ∀ x, 0 < x → HasDerivAt m (m' x) x
  /-- The backward equation `D m'' - r m + r m(x₀) = -1`. -/
  equation : ∀ x, 0 < x → HasDerivAt m' ((r * m x - r * m x₀ - 1) / D) x
  /-- The mean time stays bounded far from the target. -/
  bounded : ∃ M, ∀ x, 0 ≤ x → |m x| ≤ M

/-- The mean time `(e^{√(r/D) x₀} - 1)/r` from the starting point. -/
noncomputable def resetMeanTime (D r x₀ : ℝ) : ℝ := (exp (√(r / D) * x₀) - 1) / r

/-- **The bounded solution is unique**: `m x = e^{αx₀} (1 - e^{-αx})/r` with `α = √(r/D)`, and in
particular `m(x₀)` is `resetMeanTime`. -/
theorem eqOn_of_isResetMeanTime (hD : 0 < D) (hr : 0 < r) (hx₀ : 0 ≤ x₀)
    (h : IsResetMeanTime D r x₀ m m') :
    (∀ x, 0 ≤ x → m x = exp (√(r / D) * x₀) * (1 - exp (-(√(r / D) * x))) / r) ∧
      m x₀ = resetMeanTime D r x₀ := by
  set α := √(r / D) with hα
  have hα0 : 0 < α := sqrt_pos.2 (div_pos hr hD)
  have hα2 : α ^ 2 = r / D := sq_sqrt (div_pos hr hD).le
  set u : ℝ → ℝ := fun t => m (t / α) - m x₀ - 1 / r with hu
  set u' : ℝ → ℝ := fun t => m' (t / α) / α with hu'
  have hmaps : MapsTo (fun t => t / α) (Ici 0) (Ici 0) := fun t ht => div_nonneg ht hα0.le
  have hdiv : ContinuousOn (fun t => t / α) (Ici 0) := (continuous_id.div_const α).continuousOn
  have huc : ContinuousOn u (Ici 0) :=
    ((h.continuousOn.comp hdiv hmaps).sub continuousOn_const).sub continuousOn_const
  have huc' : ContinuousOn u' (Ici 0) := (h.continuousOn_deriv.comp hdiv hmaps).div_const α
  have h1 : ∀ t, 0 < t → HasDerivAt u (u' t) t := fun t ht => by
    have h0 := (h.hasDerivAt _ (div_pos ht hα0)).comp t ((hasDerivAt_id t).div_const α)
    refine ((h0.sub_const (m x₀)).sub_const (1 / r)).congr_deriv ?_
    rw [hu', mul_one_div]
  have h2 : ∀ t, 0 < t → HasDerivAt u' (u t - 0 * u' t) t := fun t ht => by
    have h0 := (h.equation _ (div_pos ht hα0)).comp t ((hasDerivAt_id t).div_const α)
    refine (h0.div_const α).congr_deriv ?_
    have := hr.ne'
    have := hD.ne'
    rw [zero_mul, sub_zero, mul_one_div, div_div, ← sq, hα2, hu]
    field_simp
  obtain ⟨M, hM⟩ := h.bounded
  have hub : ∀ t, 0 ≤ t → |u t| ≤ M + |m x₀| + |1 / r| := fun t ht => by
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ le_rfl)) le_rfl)
    exact hM _ (div_nonneg ht hα0.le)
  have hsol := (eq_mul_exp_of_bounded huc huc' h1 h2 hub).1
  have hroot : decayRoot 0 = -1 := by
    rw [decayRoot, neg_zero, zero_sub, zero_pow two_ne_zero, zero_add,
      show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq two_pos.le]
    ring
  have hm : ∀ x, 0 ≤ x → m x = (m x₀ + 1 / r) * (1 - exp (-(α * x))) := fun x hx => by
    have h3 := hsol (α * x) (mul_nonneg hα0.le hx)
    simp only [hu, mul_div_cancel_left₀ x hα0.ne', zero_div, h.zero, hroot, neg_one_mul] at h3
    linear_combination h3
  have h0 : m x₀ = resetMeanTime D r x₀ := by
    have h3 := hm x₀ hx₀
    rw [exp_neg] at h3
    have := (exp_pos (α * x₀)).ne'
    have := hr.ne'
    rw [resetMeanTime, ← hα]
    field_simp at h3 ⊢
    linear_combination h3
  refine ⟨fun x hx => ?_, h0⟩
  rw [hm x hx, h0, resetMeanTime, ← hα]
  have := hr.ne'
  field_simp
  ring

/-- The solution exists. -/
theorem isResetMeanTime_solution (hD : 0 < D) (hr : 0 < r) :
    IsResetMeanTime D r x₀
      (fun x => exp (√(r / D) * x₀) * (1 - exp (-(√(r / D) * x))) / r)
      (fun x => exp (√(r / D) * x₀) * (exp (-(√(r / D) * x)) * √(r / D)) / r) := by
  set α := √(r / D) with hα
  have hα0 : 0 ≤ α := sqrt_nonneg _
  have hα2 : α ^ 2 = r / D := sq_sqrt (div_pos hr hD).le
  have he : ∀ x : ℝ, HasDerivAt (fun x => exp (-(α * x))) (exp (-(α * x)) * -α) x := fun x => by
    simpa using ((hasDerivAt_id x).const_mul α).neg.exp
  refine ⟨by simp, by fun_prop, by fun_prop, fun x _ => ?_, fun x _ => ?_, ?_⟩
  · refine ((((he x).const_sub 1).const_mul _).div_const r).congr_deriv ?_
    ring
  · refine ((((he x).mul_const α).const_mul _).div_const r).congr_deriv ?_
    have e : exp (-(α * x₀)) * exp (α * x₀) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    have h1 : r * (exp (α * x₀) * (1 - exp (-(α * x))) / r)
        - r * (exp (α * x₀) * (1 - exp (-(α * x₀))) / r) - 1
        = -(exp (α * x₀) * exp (-(α * x))) := by
      rw [mul_div_cancel₀ _ hr.ne', mul_div_cancel₀ _ hr.ne']
      linear_combination e
    have e2 : α * α = r / D := by rw [← sq, hα2]
    rw [h1, show exp (α * x₀) * (exp (-(α * x)) * -α * α) / r
        = -(exp (α * x₀) * exp (-(α * x))) * (α * α) / r by ring, e2]
    have := hD.ne'
    have := hr.ne'
    field_simp
  · refine ⟨exp (α * x₀) / r, fun x hx => ?_⟩
    have h1 : exp (-(α * x)) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hα0 hx))
    have h2 : 0 ≤ 1 - exp (-(α * x)) := sub_nonneg.2 h1
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (exp_pos _).le h2) hr.le)]
    refine div_le_div_of_nonneg_right ?_ hr.le
    exact mul_le_of_le_one_right (exp_pos _).le (by linarith [exp_pos (-(α * x))])

/-- The mean time in units of the diffusion time `x₀²/D`, as a function of `z = √(r/D) x₀`. -/
theorem resetMeanTime_eq (hD : 0 < D) (hr : 0 < r) (hx₀ : 0 < x₀) :
    resetMeanTime D r x₀ = x₀ ^ 2 / D
      * ((exp (√(r / D) * x₀) - 1) / (√(r / D) * x₀) ^ 2) := by
  have := hD.ne'
  have := hr.ne'
  have := hx₀.ne'
  rw [resetMeanTime, mul_pow, sq_sqrt (div_pos hr hD).le]
  field_simp

/-- Without restarts the mean time diverges. -/
theorem tendsto_resetMeanTime_zero (hD : 0 < D) (hx₀ : 0 < x₀) :
    Tendsto (fun r => resetMeanTime D r x₀) (𝓝[>] 0) atTop := by
  have hz : Tendsto (fun r => √(r / D) * x₀) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Tendsto (fun r => √(r / D) * x₀) (𝓝 0) (𝓝 (√(0 / D) * x₀)) :=
        (by fun_prop : Continuous fun r => √(r / D) * x₀).tendsto 0
      rw [zero_div, sqrt_zero, zero_mul] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos (sqrt_pos.2 (div_pos hr hD)) hx₀
  refine ((tendsto_expSubOneDivSq_zero.comp hz).const_mul_atTop
    (div_pos (pow_pos hx₀ 2) hD)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (resetMeanTime_eq hD hr hx₀).symm

/-- With very frequent restarts the mean time diverges. -/
theorem tendsto_resetMeanTime_atTop (hD : 0 < D) (hx₀ : 0 < x₀) :
    Tendsto (fun r => resetMeanTime D r x₀) atTop atTop := by
  have hz : Tendsto (fun r => √(r / D) * x₀) atTop atTop :=
    (tendsto_sqrt_atTop.comp (tendsto_id.atTop_div_const hD)).atTop_mul_const hx₀
  refine ((tendsto_expSubOneDivSq_atTop.comp hz).const_mul_atTop
    (div_pos (pow_pos hx₀ 2) hD)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  exact (resetMeanTime_eq hD hr hx₀).symm

/-- **The best rate**: there is a `z ∈ (1.593, 1.594)`, the positive root of `z/2 = 1 - e^{-z}`,
such that the rate `D z²/x₀²` gives a shorter mean time than every other one, and this time is
`c x₀²/D` with `1.542 < c < 1.546`. -/
theorem exists_optimal_resetting (hD : 0 < D) (hx₀ : 0 < x₀) :
    ∃ z ∈ Ioo (1.593 : ℝ) 1.594, z / 2 = 1 - exp (-z) ∧
      (∀ w, 0 < w → w / 2 = 1 - exp (-w) → w = z) ∧
      (∀ r, 0 < r → r ≠ D * z ^ 2 / x₀ ^ 2 →
        resetMeanTime D (D * z ^ 2 / x₀ ^ 2) x₀ < resetMeanTime D r x₀) ∧
      resetMeanTime D (D * z ^ 2 / x₀ ^ 2) x₀ / (x₀ ^ 2 / D) ∈ Ioo (1.542 : ℝ) 1.546 := by
  obtain ⟨z, hz, hroot, huniq, hmin, -, hval⟩ := exists_minimum_expSubOneDivSq
  have hz0 : 0 < z := lt_trans (by norm_num) hz.1
  have hr0 : 0 < D * z ^ 2 / x₀ ^ 2 := div_pos (mul_pos hD (pow_pos hz0 2)) (pow_pos hx₀ 2)
  have hzr : √(D * z ^ 2 / x₀ ^ 2 / D) * x₀ = z := by
    have e : D * z ^ 2 / x₀ ^ 2 / D = (z / x₀) ^ 2 := by
      have := hD.ne'
      field_simp
    rw [e, sqrt_sq (div_pos hz0 hx₀).le, div_mul_cancel₀ _ hx₀.ne']
  have hc : 0 < x₀ ^ 2 / D := div_pos (pow_pos hx₀ 2) hD
  have hopt := resetMeanTime_eq hD hr0 hx₀
  rw [hzr] at hopt
  refine ⟨z, hz, hroot, huniq, fun r hr hne => ?_, ?_⟩
  · rw [hopt, resetMeanTime_eq hD hr hx₀]
    refine mul_lt_mul_of_pos_left (hmin _ (mul_pos (sqrt_pos.2 (div_pos hr hD)) hx₀)
      fun h => hne ?_) hc
    have h2 := congrArg (fun w => w ^ 2) h
    simp only [mul_pow, sq_sqrt (div_pos hr hD).le] at h2
    rw [← h2]
    have := hD.ne'
    have := hx₀.ne'
    field_simp
  · rwa [hopt, mul_div_cancel_left₀ _ hc.ne']

/-- **Agreement with the renewal formula**: if the search time without restarts has the Laplace
transform `e^{-√(r/D) x₀}` at `r`, the mean of the search with restarts is `resetMeanTime`. -/
theorem lintegral_resetTime_of_laplace_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ t ∂μ, 0 ≤ t) (hr : 0 < r) (hL : searchLaplace μ r = exp (-(√(r / D) * x₀))) :
    ∫⁻ ω, resetTime ω ∂resetMeasure μ r = ENNReal.ofReal (resetMeanTime D r x₀) := by
  rw [lintegral_resetTime hμ hr, meanResetTime, resetMeanTime, hL, exp_neg]
  have := (exp_pos (√(r / D) * x₀)).ne'
  have := hr.ne'
  congr 1
  field_simp

end PhysicsMath.StatisticalMechanics.StochasticResetting
