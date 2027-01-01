module

public import PhysicsMath.StatisticalMechanics.StochasticResetting.RenewalFormula

/-!
# The second moment of the search time with restarts

The total time of `RenewalFormula` has the second moment `2 (1 - L(r) - r B) / (r L(r))²` with
`B = E T e^{-rT} = -L'(r)`. It follows from the recursion over the first round.

## Physical assumptions
Those of `RenewalFormula`.

## Main results
- `lintegral_resetTime_sq`

## References
- S. Reuveni, *Optimal stochastic restart renders fluctuations in first passage times universal*,
  Phys. Rev. Lett. **116**, 170601 (2016)
- A. Pal, S. Reuveni, *First passage under restart*, Phys. Rev. Lett. **118**, 030603 (2017)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter PhysicsMath.Mathematics
open Real (exp exp_pos exp_zero exp_add)
open scoped ENNReal Topology

namespace PhysicsMath.StatisticalMechanics.StochasticResetting

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : ∀ᵐ t ∂μ, 0 ≤ t) {r : ℝ} (hr : 0 < r)
include hμ hr

private theorem integrable_second_kernel :
    Integrable (fun t => 1 - exp (-(r * t)) * (1 + r * t)) μ ∧
      ∫ t, (1 - exp (-(r * t)) * (1 + r * t)) ∂μ
        = 1 - searchLaplace μ r - r * ∫ t, t * exp (-(r * t)) ∂μ := by
  have hi := integrable_exp_neg_mul hμ hr.le
  have hj := (integrable_mul_exp_neg_mul hμ hr).const_mul r
  have e : (fun t => 1 - exp (-(r * t)) * (1 + r * t))
      = fun t => (1 - exp (-(r * t))) - r * (t * exp (-(r * t))) := by
    funext t
    ring
  rw [e]
  refine ⟨((integrable_const 1).sub hi).sub hj, ?_⟩
  have h1 : Integrable (fun t => 1 - exp (-(r * t))) μ := (integrable_const 1).sub hi
  rw [integral_sub h1 hj, integral_sub (integrable_const _) hi, integral_const_mul]
  simp [searchLaplace]

omit [IsProbabilityMeasure μ] hμ hr in
private theorem second_kernel_nonneg (t : ℝ) :
    0 ≤ 1 - exp (-(r * t)) * (1 + r * t) := by
  have h := Real.add_one_le_exp (r * t)
  rw [sub_nonneg, Real.exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_one]
  linarith

/-- `E min(T, R)²`. -/
private theorem lintegral_resetRoundTime_sq :
    ∫⁻ a, resetRoundTime a ^ 2 ∂μ.prod (expMeasure r) = ENNReal.ofReal
      (2 * (1 - searchLaplace μ r - r * ∫ t, t * exp (-(r * t)) ∂μ) / r ^ 2) := by
  obtain ⟨hi, he⟩ := integrable_second_kernel hμ hr
  rw [lintegral_round hμ hr (measurable_resetRoundTime.pow_const 2)
    (h := fun t => 2 * (1 - exp (-(r * t)) * (1 + r * t)) / r ^ 2)
    ((hi.const_mul 2).div_const _)
    (fun t ht => div_nonneg (mul_nonneg two_pos.le (second_kernel_nonneg t))
      (sq_nonneg _)) fun t ht => ?_, integral_div, integral_const_mul, he]
  have e : ∀ᵐ y ∂expMeasure r, resetRoundTime (t, y) ^ 2 = ENNReal.ofReal (min t y ^ 2) := by
    have := isProbabilityMeasure_expMeasure hr
    have h0 : expMeasure r (Iio 0) = 0 := by
      have h := expMeasure_Ici hr le_rfl
      rw [mul_zero, neg_zero, exp_zero, ENNReal.ofReal_one] at h
      rw [← compl_Ici, prob_compl_eq_one_sub measurableSet_Ici, h, tsub_self]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with y hy
    rw [resetRoundTime, ← ENNReal.ofReal_pow (le_min ht (not_lt.1 hy))]
  rw [lintegral_congr_ae e, lintegral_expMeasure_min hr (g := fun s => s ^ 2) (by fun_prop)
    (fun s _ => sq_nonneg s) ht, integral_rate_mul_exp_two hr]
  congr 1
  ring

/-- `E[min(T, R) ; R < T]`. -/
private theorem lintegral_resetRoundTime_mul_failed :
    ∫⁻ a, resetRoundTime a * resetFailed a ∂μ.prod (expMeasure r) = ENNReal.ofReal
      ((1 - searchLaplace μ r - r * ∫ t, t * exp (-(r * t)) ∂μ) / r) := by
  obtain ⟨hi, he⟩ := integrable_second_kernel hμ hr
  rw [lintegral_round hμ hr (measurable_resetRoundTime.fun_mul measurable_resetFailed)
    (h := fun t => (1 - exp (-(r * t)) * (1 + r * t)) / r) (hi.div_const _)
    (fun t ht => div_nonneg (second_kernel_nonneg t) hr.le) fun t ht => ?_,
    integral_div, he]
  have e : ∀ y, resetRoundTime (t, y) * resetFailed (t, y)
      = if y < t then ENNReal.ofReal y else 0 := fun y => by
    unfold resetRoundTime resetFailed
    split_ifs with h
    · rw [mul_one, min_eq_right h.le]
    · rw [mul_zero]
  simp only [e]
  rw [lintegral_expMeasure_ite hr (g := fun s => s) continuous_id (fun _ h => h) ht,
    integral_rate_mul_exp_one hr]

/-! ### The second moment of the total time -/

/-- **The second moment of the total time**: `2 (1 - L(r) - r B) / (r L(r))²` with
`B = E T e^{-rT}`, which is `-L'(r)`. -/
theorem lintegral_resetTime_sq :
    ∫⁻ ω, resetTime ω ^ 2 ∂resetMeasure μ r = ENNReal.ofReal
      (2 * (1 - searchLaplace μ r - r * ∫ t, t * exp (-(r * t)) ∂μ)
        / (r * searchLaplace μ r) ^ 2) := by
  have := isProbabilityMeasure_round (μ := μ) hr
  set L : ℝ := searchLaplace μ r with hL
  set K : ℝ := 1 - L - r * ∫ t, t * exp (-(r * t)) ∂μ with hK
  have hL0 : 0 < L := searchLaplace_pos hμ hr.le
  have hL1 : L ≤ 1 := searchLaplace_le_one hμ hr.le
  have hK0 : 0 ≤ K := by
    obtain ⟨-, he⟩ := integrable_second_kernel hμ hr
    rw [hK, hL, ← he]
    exact integral_nonneg_of_ae (hμ.mono fun t ht => second_kernel_nonneg t)
  set M : ℝ := (1 - L) / (r * L) with hM
  have hM0 : 0 ≤ M := div_nonneg (sub_nonneg.2 hL1) (mul_pos hr hL0).le
  set D : ℝ := 2 * K / (r * L) ^ 2 with hD
  have hD0 : 0 ≤ D := div_nonneg (mul_nonneg two_pos.le hK0) (sq_nonneg _)
  -- The partial sums `S n` and their first and second moments.
  set S : ℕ → (ℕ → ℝ × ℝ) → ℝ≥0∞ := fun n ω => ∑ k ∈ Finset.range n, resetContribution k ω
    with hS
  have hSm : ∀ n, Measurable (S n) := fun n =>
    Finset.measurable_sum _ fun k _ => measurable_resetContribution k
  set q := ENNReal.ofReal (1 - L) with hq
  set I : ℕ → ℝ≥0∞ := fun n => ∫⁻ ω, S n ω ∂resetMeasure μ r with hI
  set J : ℕ → ℝ≥0∞ := fun n => ∫⁻ ω, S n ω ^ 2 ∂resetMeasure μ r with hJ
  have hImono : Monotone S := fun a b h ω =>
    Finset.sum_le_sum_of_subset (Finset.range_mono h)
  have hIlim : Tendsto I atTop (𝓝 (ENNReal.ofReal M)) := by
    have e : I = fun n => ∑ k ∈ Finset.range n,
        q ^ k * ENNReal.ofReal ((1 - L) / r) := by
      funext n
      simp only [hI, hS]
      rw [lintegral_finsetSum _ fun k _ => measurable_resetContribution k]
      exact Finset.sum_congr rfl fun k _ => lintegral_resetContribution hμ hr k
    rw [e, show ENNReal.ofReal M = ∑' k, q ^ k * ENNReal.ofReal ((1 - L) / r) by
      rw [ENNReal.tsum_mul_right]
      exact (tsum_pow_failed hμ hr).symm]
    exact ENNReal.tendsto_nat_tsum _
  have hrec : ∀ n, J (n + 1) = ENNReal.ofReal (2 * K / r ^ 2)
      + 2 * ENNReal.ofReal (K / r) * I n + q * J n := fun n => by
    have e : ∀ ω, S (n + 1) ω ^ 2 = resetRoundTime (ω 0) ^ 2
        + (resetRoundTime (ω 0) * resetFailed (ω 0)) * (2 * S n (fun m => ω (m + 1)))
        + resetFailed (ω 0) * S n (fun m => ω (m + 1)) ^ 2 := fun ω => by
      have h : S (n + 1) ω
          = resetRoundTime (ω 0) + resetFailed (ω 0) * S n (fun m => ω (m + 1)) := by
        simp only [hS]
        rw [Finset.sum_range_succ', add_comm, Finset.mul_sum]
        congr 1
        · simp [resetContribution]
        · exact Finset.sum_congr rfl fun k _ => resetContribution_succ k ω
      have hf : resetFailed (ω 0) ^ 2 = resetFailed (ω 0) := by
        unfold resetFailed
        split_ifs <;> simp
      rw [h, add_sq, mul_pow, hf]
      ring
    have h1 : Measurable fun ω : ℕ → ℝ × ℝ => resetRoundTime (ω 0) ^ 2 :=
      (measurable_resetRoundTime.comp (measurable_pi_apply 0)).pow_const 2
    have hshift : Measurable fun ω : ℕ → ℝ × ℝ => fun m => ω (m + 1) :=
      Measurable.of_eval fun m => measurable_pi_apply _
    have h3 : Measurable fun ω : ℕ → ℝ × ℝ =>
        resetFailed (ω 0) * S n (fun m => ω (m + 1)) ^ 2 :=
      (measurable_resetFailed.comp (measurable_pi_apply 0)).mul (((hSm n).comp hshift).pow_const 2)
    simp only [hJ, e]
    rw [lintegral_add_right _ h3, lintegral_add_left h1,
      lintegral_first (μ := μ) hr (φ := fun a => resetRoundTime a ^ 2)
        (measurable_resetRoundTime.pow_const 2),
      lintegral_resetFailed_mul_tail (μ := μ) hr (G := fun ω => 2 * S n ω) ((hSm n).const_mul 2)
        (φ := fun a => resetRoundTime a * resetFailed a)
        (measurable_resetRoundTime.fun_mul measurable_resetFailed),
      lintegral_resetFailed_mul_tail (μ := μ) hr (G := fun ω => S n ω ^ 2) ((hSm n).pow_const 2)
        measurable_resetFailed,
      lintegral_resetRoundTime_sq hμ hr, lintegral_resetRoundTime_mul_failed hμ hr,
      lintegral_resetFailed hμ hr,
      lintegral_const_mul _ (hSm n)]
    simp only [hI, ← hL, ← hK, ← hq]
    ring
  have hfix : ENNReal.ofReal (2 * K / r ^ 2) + 2 * ENNReal.ofReal (K / r) * ENNReal.ofReal M
      + q * ENNReal.ofReal D = ENNReal.ofReal D := by
    have h1 : 0 ≤ 2 * K / r ^ 2 := div_nonneg (mul_nonneg two_pos.le hK0) (sq_nonneg _)
    have h2 : 0 ≤ 2 * (K / r) * M :=
      mul_nonneg (mul_nonneg two_pos.le (div_nonneg hK0 hr.le)) hM0
    rw [hq, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul two_pos.le,
      ← ENNReal.ofReal_mul (mul_nonneg two_pos.le (div_nonneg hK0 hr.le)),
      ← ENNReal.ofReal_mul (sub_nonneg.2 hL1), ← ENNReal.ofReal_add h1 h2,
      ← ENNReal.ofReal_add (add_nonneg h1 h2) (mul_nonneg (sub_nonneg.2 hL1) hD0)]
    congr 1
    rw [hM, hD]
    field_simp
    ring
  have hIle : ∀ n, I n ≤ ENNReal.ofReal M := fun n =>
    (show Monotone I from fun a b h => lintegral_mono (hImono h)).ge_of_tendsto hIlim n
  have hJle : ∀ n, J n ≤ ENNReal.ofReal D := fun n => by
    induction n with
    | zero => simp [hJ, hS]
    | succ n ih =>
      rw [hrec]
      exact le_of_le_of_eq (add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl (hIle n)))
        (mul_le_mul' le_rfl ih)) hfix
  -- Monotone convergence.
  have hSq : ∀ ω, resetTime ω ^ 2 = ⨆ n, S n ω ^ 2 := fun ω => by
    rw [resetTime_eq_tsum, ENNReal.tsum_eq_iSup_nat]
    exact (ENNReal.iSup_pow _ _)
  have hJmono : Monotone J := fun a b h =>
    lintegral_mono fun ω => pow_le_pow_left (hImono h ω) 2
  have hJsup : ∫⁻ ω, resetTime ω ^ 2 ∂resetMeasure μ r = ⨆ n, J n := by
    simp only [hSq]
    exact lintegral_iSup (fun n => (hSm n).pow_const 2)
      fun a b h ω => pow_le_pow_left (hImono h ω) 2
  have hJlim := tendsto_atTop_iSup hJmono
  set X := ⨆ n, J n with hX
  have hXtop : X ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_le hJle)
  have hXeq : X = ENNReal.ofReal (2 * K / r ^ 2)
      + 2 * ENNReal.ofReal (K / r) * ENNReal.ofReal M + q * X := by
    refine tendsto_nhds_unique (hJlim.comp (tendsto_add_atTop_nat 1)) ?_
    have h := ((ENNReal.Tendsto.const_mul hIlim (a := 2 * ENNReal.ofReal (K / r))
      (Or.inr (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top))).const_add
      (ENNReal.ofReal (2 * K / r ^ 2))).add (ENNReal.Tendsto.const_mul hJlim (a := q)
      (Or.inr ENNReal.ofReal_ne_top))
    exact h.congr fun n => (hrec n).symm
  rw [hJsup]
  -- The linear equation `X = c + q X` has one finite solution.
  have hq1 : q.toReal = 1 - L := ENNReal.toReal_ofReal (sub_nonneg.2 hL1)
  have hc : ENNReal.ofReal (2 * K / r ^ 2) + 2 * ENNReal.ofReal (K / r) * ENNReal.ofReal M ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top⟩
  have h1 := congrArg ENNReal.toReal hXeq
  have h2 := congrArg ENNReal.toReal hfix
  rw [ENNReal.toReal_add hc (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hXtop),
    ENNReal.toReal_mul, hq1] at h1
  rw [ENNReal.toReal_add hc (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul, hq1, ENNReal.toReal_ofReal hD0] at h2
  have h3 : X.toReal = D := by
    have : L * (X.toReal - D) = 0 := by linear_combination h1 + h2
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hL0.ne')
  rw [← h3, ENNReal.ofReal_toReal hXtop]

end PhysicsMath.StatisticalMechanics.StochasticResetting
