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
    integral_rate_mul_exp_one]

/-! ### The second moment of the total time -/

omit [IsProbabilityMeasure μ] hμ hr in
/-- The recursion over the first round for the total time. -/
private theorem resetTime_eq_first_add (ω : ℕ → ℝ × ℝ) :
    resetTime ω
      = resetRoundTime (ω 0) + resetFailed (ω 0) * resetTime (fun m => ω (m + 1)) := by
  rw [resetTime_eq_tsum, resetTime_eq_tsum, tsum_eq_zero_add' CompleteLattice.summable,
    ← ENNReal.tsum_mul_left]
  congr 1
  · simp [resetContribution]
  · exact tsum_congr fun k => resetContribution_succ k ω

/-- The second moment of a first round followed, if interrupted, by a quantity `G` of the later
rounds. -/
private theorem lintegral_first_add_tail_sq {G : (ℕ → ℝ × ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, (resetRoundTime (ω 0) + resetFailed (ω 0) * G (fun m => ω (m + 1))) ^ 2
        ∂resetMeasure μ r
      = ENNReal.ofReal
          (2 * (1 - searchLaplace μ r - r * ∫ t, t * exp (-(r * t)) ∂μ) / r ^ 2)
        + 2 * ENNReal.ofReal
            ((1 - searchLaplace μ r - r * ∫ t, t * exp (-(r * t)) ∂μ) / r)
          * ∫⁻ ω, G ω ∂resetMeasure μ r
        + ENNReal.ofReal (1 - searchLaplace μ r) * ∫⁻ ω, G ω ^ 2 ∂resetMeasure μ r := by
  have := isProbabilityMeasure_round (μ := μ) hr
  have e : ∀ ω : ℕ → ℝ × ℝ,
      (resetRoundTime (ω 0) + resetFailed (ω 0) * G (fun m => ω (m + 1))) ^ 2
        = resetRoundTime (ω 0) ^ 2
          + (resetRoundTime (ω 0) * resetFailed (ω 0)) * (2 * G (fun m => ω (m + 1)))
          + resetFailed (ω 0) * G (fun m => ω (m + 1)) ^ 2 := fun ω => by
    have hf : resetFailed (ω 0) ^ 2 = resetFailed (ω 0) := by
      unfold resetFailed
      split_ifs <;> simp
    rw [add_sq, mul_pow, hf]
    ring
  have h1 : Measurable fun ω : ℕ → ℝ × ℝ => resetRoundTime (ω 0) ^ 2 :=
    (measurable_resetRoundTime.comp (measurable_pi_apply 0)).pow_const 2
  have hshift : Measurable fun ω : ℕ → ℝ × ℝ => fun m => ω (m + 1) :=
    Measurable.of_eval fun m => measurable_pi_apply _
  have h3 : Measurable fun ω : ℕ → ℝ × ℝ => resetFailed (ω 0) * G (fun m => ω (m + 1)) ^ 2 :=
    (measurable_resetFailed.comp (measurable_pi_apply 0)).mul ((hG.comp hshift).pow_const 2)
  simp only [e]
  rw [lintegral_add_right _ h3, lintegral_add_left h1,
    lintegral_first (μ := μ) hr (φ := fun a => resetRoundTime a ^ 2)
      (measurable_resetRoundTime.pow_const 2),
    lintegral_resetFailed_mul_tail (μ := μ) hr (G := fun ω => 2 * G ω) (hG.const_mul 2)
      (φ := fun a => resetRoundTime a * resetFailed a)
      (measurable_resetRoundTime.fun_mul measurable_resetFailed),
    lintegral_resetFailed_mul_tail (μ := μ) hr (G := fun ω => G ω ^ 2) (hG.pow_const 2)
      measurable_resetFailed,
    lintegral_resetRoundTime_sq hμ hr, lintegral_resetRoundTime_mul_failed hμ hr,
    lintegral_resetFailed hμ hr, lintegral_const_mul _ hG]
  ring

/-- **The second moment of the total time**: `2 (1 - L(r) - r B) / (r L(r))²` with
`B = E T e^{-rT}`, which is `-L'(r)`. -/
theorem lintegral_resetTime_sq :
    ∫⁻ ω, resetTime ω ^ 2 ∂resetMeasure μ r = ENNReal.ofReal
      (2 * (1 - searchLaplace μ r - r * ∫ t, t * exp (-(r * t)) ∂μ)
        / (r * searchLaplace μ r) ^ 2) := by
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
  have hmean : ∫⁻ ω, resetTime ω ∂resetMeasure μ r = ENNReal.ofReal M :=
    lintegral_resetTime hμ hr
  set D : ℝ := 2 * K / (r * L) ^ 2 with hD
  have hD0 : 0 ≤ D := div_nonneg (mul_nonneg two_pos.le hK0) (sq_nonneg _)
  set c := ENNReal.ofReal (2 * K / r ^ 2) + 2 * ENNReal.ofReal (K / r) * ENNReal.ofReal M with hc
  set q := ENNReal.ofReal (1 - L) with hq
  -- `D` solves the linear equation `X = c + q X`.
  have hfix : c + q * ENNReal.ofReal D = ENNReal.ofReal D := by
    have h1 : 0 ≤ 2 * K / r ^ 2 := div_nonneg (mul_nonneg two_pos.le hK0) (sq_nonneg _)
    have h2 : 0 ≤ 2 * (K / r) * M :=
      mul_nonneg (mul_nonneg two_pos.le (div_nonneg hK0 hr.le)) hM0
    rw [hc, hq, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul two_pos.le,
      ← ENNReal.ofReal_mul (mul_nonneg two_pos.le (div_nonneg hK0 hr.le)),
      ← ENNReal.ofReal_mul (sub_nonneg.2 hL1), ← ENNReal.ofReal_add h1 h2,
      ← ENNReal.ofReal_add (add_nonneg h1 h2) (mul_nonneg (sub_nonneg.2 hL1) hD0)]
    congr 1
    rw [hM, hD]
    field_simp
    ring
  -- The partial sums are at most `D`.
  set S : ℕ → (ℕ → ℝ × ℝ) → ℝ≥0∞ := fun n ω => ∑ k ∈ Finset.range n, resetContribution k ω
    with hS
  have hSm : ∀ n, Measurable (S n) := fun n =>
    Finset.measurable_sum _ fun k _ => measurable_resetContribution k
  have hSsucc : ∀ n ω, S (n + 1) ω
      = resetRoundTime (ω 0) + resetFailed (ω 0) * S n (fun m => ω (m + 1)) := fun n ω => by
    simp only [hS]
    rw [Finset.sum_range_succ', add_comm, Finset.mul_sum]
    congr 1
    · simp [resetContribution]
    · exact Finset.sum_congr rfl fun k _ => resetContribution_succ k ω
  have hSle : ∀ n, ∫⁻ ω, S n ω ∂resetMeasure μ r ≤ ENNReal.ofReal M := fun n => by
    rw [← hmean]
    refine lintegral_mono fun ω => ?_
    rw [resetTime_eq_tsum]
    exact sum_le_tsum _
  have hJle : ∀ n, ∫⁻ ω, S n ω ^ 2 ∂resetMeasure μ r ≤ ENNReal.ofReal D := fun n => by
    induction n with
    | zero => simp [hS]
    | succ n ih =>
      simp only [hSsucc]
      rw [lintegral_first_add_tail_sq hμ hr (hSm n), ← hL, ← hK, ← hq]
      exact le_of_le_of_eq (add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl (hSle n)))
        (mul_le_mul' le_rfl ih)) hfix
  -- Monotone convergence and the recursion over the first round.
  set X := ∫⁻ ω, resetTime ω ^ 2 ∂resetMeasure μ r with hX
  have hXle : X ≤ ENNReal.ofReal D := by
    have hmono : ∀ ω, Monotone fun n => S n ω := fun ω a b h =>
      Finset.sum_le_sum_of_subset (Finset.range_mono h)
    have hSq : ∀ ω, resetTime ω ^ 2 = ⨆ n, S n ω ^ 2 := fun ω => by
      rw [resetTime_eq_tsum, ENNReal.tsum_eq_iSup_nat]
      exact ENNReal.iSup_pow _ _
    simp only [hX, hSq]
    rw [lintegral_iSup (fun n => (hSm n).pow_const 2)
      fun a b h ω => pow_le_pow_left (hmono ω h) 2]
    exact iSup_le hJle
  have hXeq : X = c + q * X := by
    have hm : Measurable resetTime := by
      rw [funext resetTime_eq_tsum]
      exact Measurable.tsum measurable_resetContribution
    have h := lintegral_first_add_tail_sq hμ hr hm
    simp only [fun ω => (resetTime_eq_first_add ω).symm] at h
    rwa [hmean, ← hL, ← hK, ← hq, ← hc, ← hX] at h
  have hXtop : X ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hXle
  have hcX : c ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top⟩
  have hq1 : q.toReal = 1 - L := ENNReal.toReal_ofReal (sub_nonneg.2 hL1)
  have h1 := congrArg ENNReal.toReal hXeq
  have h2 := congrArg ENNReal.toReal hfix
  rw [ENNReal.toReal_add hcX (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hXtop),
    ENNReal.toReal_mul, hq1] at h1
  rw [ENNReal.toReal_add hcX (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul, hq1, ENNReal.toReal_ofReal hD0] at h2
  have h3 : X.toReal = D := by
    have : L * (X.toReal - D) = 0 := by linear_combination h1 + h2
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hL0.ne')
  rw [← h3, ENNReal.ofReal_toReal hXtop]

end PhysicsMath.StatisticalMechanics.StochasticResetting
