module

public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import PhysicsMath.Mathematics.GaussEquation

/-!
# The hypergeometric series near `u = 1`

If `Re(a + b - c) > 0` and neither `a` nor `b` is in `-ℕ`, the series `₂F₁(a, b; c; u)` is not
bounded as `u → 1⁻`. So a solution of Gauss's equation that is regular at `0` and at `1` has `a` or
`b` in `-ℕ`, and is a polynomial. Pure analysis; no physical assumption is used.

## Main results
- `tendsto_norm_gaussSeries_atTop`
- `not_eventuallyEq_gaussSeries_comp_one_sub`: the series agrees near `1` with no function that is
  analytic in `1 - u`
-/

@[expose] public section

open Filter Set Finset Complex
open scoped Topology

namespace PhysicsMath.Mathematics

variable {a b c : ℂ} {u : ℝ}

/-! ### The behaviour at `u = 1` -/

private theorem natCast_add_ne_zero {x : ℂ} (hx : 0 < x.re) (k : ℕ) : x + k ≠ 0 := fun h => by
  have := congrArg re h
  rw [add_re, natCast_re, zero_re] at this
  linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]

private theorem gaussCoeff_eq_prod (a b c : ℂ) (k : ℕ) :
    gaussCoeff a b c k = (∏ j ∈ range k, (a + j)) * (∏ j ∈ range k, (b + j))
      / ((∏ j ∈ range k, (c + j)) * k.factorial) := by
  induction k with
  | zero => simp [gaussCoeff]
  | succ k ih =>
    rw [gaussCoeff, ih, prod_range_succ, prod_range_succ, prod_range_succ, Nat.factorial_succ,
      div_mul_div_comm]
    push_cast
    ring

/-- `(w)_k/k!`. -/
private theorem gaussCoeff_one_one (w : ℂ) (k : ℕ) :
    gaussCoeff w 1 1 k = (∏ j ∈ range k, (w + j)) / k.factorial := by
  have h : ∏ j ∈ range k, ((1 : ℂ) + j) = k.factorial := by
    rw [← prod_range_add_one_eq_factorial]
    push_cast
    exact prod_congr rfl fun j _ => add_comm _ _
  rw [gaussCoeff_eq_prod, h, mul_div_mul_right _ _ (by exact_mod_cast k.factorial_ne_zero)]

/-- The rising product, written with the approximants of Euler's limit for `Γ`. -/
private theorem prod_add_eq_div_GammaSeq (x : ℂ) {n : ℕ} (hn : n ≠ 0) :
    ∏ j ∈ range (n + 1), (x + j) = (n : ℂ) ^ x * n.factorial / GammaSeq x n := by
  have h1 : (n : ℂ) ^ x * n.factorial ≠ 0 :=
    mul_ne_zero (by simp [cpow_eq_zero_iff, hn]) (by exact_mod_cast n.factorial_ne_zero)
  rw [GammaSeq, div_div_cancel₀ h1]

private theorem Gamma_ne_zero_of_add_natCast {x : ℂ} (hx : ∀ k : ℕ, x + k ≠ 0) : Gamma x ≠ 0 :=
  Gamma_ne_zero fun m h => hx m (by rw [h, neg_add_cancel])

/-- The coefficients behave like those of `(1-u)^{-(a+b-c)}`, up to a constant factor. -/
private theorem tendsto_gaussCoeff_div (ha : ∀ k : ℕ, a + k ≠ 0) (hb : ∀ k : ℕ, b + k ≠ 0)
    (hc : ∀ k : ℕ, c + k ≠ 0) (hw : ∀ k : ℕ, a + b - c + k ≠ 0) :
    ∃ K, K ≠ 0
      ∧ Tendsto (fun k => gaussCoeff a b c k / gaussCoeff (a + b - c) 1 1 k) atTop (𝓝 K) := by
  set w := a + b - c with hw'
  refine ⟨Gamma c * Gamma w / (Gamma a * Gamma b),
    div_ne_zero (mul_ne_zero (Gamma_ne_zero_of_add_natCast hc) (Gamma_ne_zero_of_add_natCast hw))
      (mul_ne_zero (Gamma_ne_zero_of_add_natCast ha) (Gamma_ne_zero_of_add_natCast hb)),
    (tendsto_add_atTop_iff_nat 1).1 ?_⟩
  have h := ((GammaSeq_tendsto_Gamma c).mul (GammaSeq_tendsto_Gamma w)).div
    ((GammaSeq_tendsto_Gamma a).mul (GammaSeq_tendsto_Gamma b))
    (mul_ne_zero (Gamma_ne_zero_of_add_natCast ha) (Gamma_ne_zero_of_add_natCast hb))
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hpow : (n : ℂ) ^ a * (n : ℂ) ^ b = (n : ℂ) ^ c * (n : ℂ) ^ w := by
    rw [← cpow_add _ _ hn', ← cpow_add _ _ hn', hw', add_sub_cancel]
  have nz : ∀ x : ℂ, (∀ k : ℕ, x + k ≠ 0) → GammaSeq x n ≠ 0 := fun x hx => by
    refine div_ne_zero (mul_ne_zero (by simp [cpow_eq_zero_iff, hn]) ?_)
      (prod_ne_zero_iff.2 fun j _ => hx j)
    exact_mod_cast n.factorial_ne_zero
  have h2 : ((n + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (n + 1).factorial_ne_zero
  have h3 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h4 : ∀ x : ℂ, (n : ℂ) ^ x ≠ 0 := fun x => by simp [cpow_eq_zero_iff, hn]
  have := nz a ha
  have := nz b hb
  have := nz c hc
  have := nz w hw
  have := h4 a
  have := h4 b
  have := h4 c
  have := h4 w
  simp only [Pi.div_apply]
  rw [gaussCoeff_eq_prod, gaussCoeff_one_one, prod_add_eq_div_GammaSeq a hn,
    prod_add_eq_div_GammaSeq b hn, prod_add_eq_div_GammaSeq c hn,
    prod_add_eq_div_GammaSeq w hn]
  field_simp
  linear_combination -hpow

/-- The coefficients of `(1-u)^{-w}` are bounded by those of `(1-u)^{-Re w}`. -/
private theorem exists_norm_gaussCoeff_le {w : ℂ} (hw : 0 < w.re) :
    ∃ C > 0, ∀ k, ‖gaussCoeff w 1 1 k‖ ≤ C * ‖gaussCoeff w.re 1 1 k‖ := by
  set σ : ℝ := w.re with hσ
  have hw0 := natCast_add_ne_zero (hσ ▸ hw)
  have hσ0 := natCast_add_ne_zero (x := (σ : ℂ)) (by rwa [ofReal_re])
  have pos : ∀ k, 0 < ‖gaussCoeff σ 1 1 k‖ := fun k => by
    rw [gaussCoeff_one_one]
    exact norm_pos_iff.2 (div_ne_zero (prod_ne_zero_iff.2 fun j _ => hσ0 j)
      (by exact_mod_cast k.factorial_ne_zero))
  have lim : Tendsto (fun k => ‖gaussCoeff w 1 1 k‖ / ‖gaussCoeff σ 1 1 k‖) atTop
      (𝓝 (‖Gamma σ‖ / ‖Gamma w‖)) := by
    refine (tendsto_add_atTop_iff_nat 1).1 ?_
    refine ((GammaSeq_tendsto_Gamma σ).norm.div (GammaSeq_tendsto_Gamma w).norm
      (norm_ne_zero_iff.2 (Gamma_ne_zero_of_add_natCast hw0))).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hpow : ‖(n : ℂ) ^ w‖ = ‖(n : ℂ) ^ (σ : ℂ)‖ := by
      rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), ofReal_re]
    have h1 : ‖(n : ℂ) ^ (σ : ℂ)‖ ≠ 0 :=
      norm_ne_zero_iff.2 (by simp [cpow_eq_zero_iff, hn])
    have h2 : ((n + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (n + 1).factorial_ne_zero
    have h3 : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    simp only [Pi.div_apply]
    rw [gaussCoeff_one_one, gaussCoeff_one_one, prod_add_eq_div_GammaSeq w hn,
      prod_add_eq_div_GammaSeq σ hn]
    simp only [norm_div, norm_mul, Complex.norm_natCast, hpow]
    field_simp
  obtain ⟨C, hC⟩ := lim.bddAbove_range
  refine ⟨max C 1, lt_max_of_lt_right one_pos, fun k => ?_⟩
  exact (div_le_iff₀ (pos k)).1 ((hC ⟨k, rfl⟩).trans (le_max_left C 1))

/-- `∑ (w)_k/k! u^k = (1-u)^{-w}`. -/
private theorem gaussSeries_binomial (w : ℂ) (hu : |u| < 1) :
    gaussSeries w 1 1 u = exp (-w * Real.log (1 - u)) := by
  have h := (one_add_cpow_hasFPowerSeriesOnBall_zero (a := -w)).sum (y := -(u : ℂ))
    (by simpa [← ofReal_norm] using hu)
  rw [binomialSeries_eq_ordinaryHypergeometricSeries (b := (1 : ℂ))
    (fun k h => natCast_add_ne_zero (x := 1) one_pos k (by rw [h, add_neg_cancel])), neg_neg] at h
  have e : gaussSeries w 1 1 u = (1 + (0 + -(u : ℂ))) ^ (-w) := by
    rw [gaussSeries_eq_ordinaryHypergeometric, h, ordinaryHypergeometric,
      FormalMultilinearSeries.sum]
    unfold FormalMultilinearSeries.sum
    congr 1
    funext n
    rw [FormalMultilinearSeries.compContinuousLinearMap_apply]
    congr 1
    funext i
    simp
  have h1 : (0 : ℝ) < 1 - u := sub_pos.2 (abs_lt.1 hu).2
  have h2 : (1 + (0 + -(u : ℂ))) = ((1 - u : ℝ) : ℂ) := by push_cast; ring
  rw [e, h2, cpow_def_of_ne_zero (ofReal_ne_zero.2 h1.ne'), ← ofReal_log h1.le, mul_comm]

/-- A power series whose coefficients are eventually bounded by `ε h k` is bounded by `ε` times
the series of `h`, up to a constant. -/
private theorem norm_tsum_mul_pow_le {g : ℕ → ℂ} {h : ℕ → ℝ} {ε u S : ℝ} {N : ℕ} (h0 : 0 ≤ u)
    (h1 : u ≤ 1) (hh : ∀ k, 0 ≤ h k) (hε : 0 ≤ ε) (hS : HasSum (fun k => h k * u ^ k) S)
    (tail : ∀ k, N ≤ k → ‖g k‖ ≤ ε * h k) :
    ‖∑' k, g k * (u : ℂ) ^ k‖ ≤ (∑ k ∈ range N, ‖g k‖) + ε * S := by
  have head : HasSum (fun k => if k < N then ‖g k‖ else 0) (∑ k ∈ range N, ‖g k‖) := by
    rw [← sum_congr rfl fun k hk => (ite_eq_left (Finset.mem_range.1 hk) :
      (if k < N then ‖g k‖ else (0 : ℝ)) = ‖g k‖)]
    exact hasSum_sum_of_ne_finset_zero fun k hk => ite_eq_right (by simpa using hk)
  refine tsum_of_norm_bounded (head.add (hS.mul_left ε)) fun k => ?_
  have h2 : 0 ≤ ε * (h k * u ^ k) := mul_nonneg hε (mul_nonneg (hh k) (pow_nonneg h0 _))
  rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg h0]
  split
  · exact le_add_of_le_of_nonneg (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ h0 h1)) h2
  · rw [zero_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (tail k (not_lt.1 ‹_›)) (pow_nonneg h0 _)

/-- **Not bounded at `u = 1`**: if `Re(a+b-c) > 0` and none of `a`, `b`, `c` is in `-ℕ`, the
series grows without bound. -/
theorem tendsto_norm_gaussSeries_atTop (ha : ∀ k : ℕ, a + k ≠ 0) (hb : ∀ k : ℕ, b + k ≠ 0)
    (hc : ∀ k : ℕ, c + k ≠ 0) (hw : 0 < (a + b - c).re) :
    Tendsto (fun u => ‖gaussSeries a b c u‖) (𝓝[<] 1) atTop := by
  set w := a + b - c with hw'
  set σ : ℝ := w.re with hσ
  obtain ⟨K, hK, hd⟩ := tendsto_gaussCoeff_div ha hb hc (hw' ▸ natCast_add_ne_zero (hσ ▸ hw))
  obtain ⟨C, hC0, hC⟩ := exists_norm_gaussCoeff_le (w := w) (hσ ▸ hw)
  rw [← hw'] at hd
  rw [← hσ] at hC
  -- the coefficients of `(1-u)^{-σ}` are positive
  set h : ℕ → ℝ := fun k => (∏ j ∈ range k, (σ + j)) / k.factorial with hh
  have hh0 : ∀ k, 0 ≤ h k := fun k => by
    refine div_nonneg (prod_nonneg fun j _ => add_nonneg hw.le j.cast_nonneg) (Nat.cast_nonneg _)
  have eh : ∀ k, gaussCoeff σ 1 1 k = (h k : ℂ) := fun k => by
    rw [gaussCoeff_one_one, hh]
    push_cast
    rfl
  have e0 : ∀ k, gaussCoeff w 1 1 k ≠ 0 := fun k => by
    rw [gaussCoeff_one_one]
    exact div_ne_zero (prod_ne_zero_iff.2 fun j _ => natCast_add_ne_zero (hσ ▸ hw) j)
      (by exact_mod_cast k.factorial_ne_zero)
  -- the main term and the rest
  have hK2 : 0 < ‖K‖ / 2 := half_pos (norm_pos_iff.2 hK)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 hd) _ (div_pos hK2 hC0))
  set g : ℕ → ℂ := fun k => gaussCoeff a b c k - K * gaussCoeff w 1 1 k with hg
  have tail : ∀ k, N ≤ k → ‖g k‖ ≤ ‖K‖ / 2 * h k := by
    intro k hk
    have hk' := (hN k hk).le
    rw [dist_eq_norm] at hk'
    have e : g k = (gaussCoeff a b c k / gaussCoeff w 1 1 k - K) * gaussCoeff w 1 1 k := by
      rw [hg]
      dsimp only
      rw [sub_mul, div_mul_cancel₀ _ (e0 k)]
    have hCk := hC k
    rw [eh, norm_real, Real.norm_of_nonneg (hh0 k)] at hCk
    rw [e, norm_mul]
    refine (mul_le_mul hk' hCk (norm_nonneg _) (div_pos hK2 hC0).le).trans_eq ?_
    field_simp
  have bound : ∀ u ∈ Ioo (0 : ℝ) 1,
      ‖K‖ / 2 * Real.exp (-σ * Real.log (1 - u)) - ∑ k ∈ range N, ‖g k‖
        ≤ ‖gaussSeries a b c u‖ := by
    intro u hu
    have hu' : |u| < 1 := abs_lt.2 ⟨by linarith [hu.1], hu.2⟩
    have sg : HasSum (fun k => g k * (u : ℂ) ^ k)
        (gaussSeries a b c u - K * gaussSeries w 1 1 u) :=
      ((hasSum_gaussSeries a b c hu').sub ((hasSum_gaussSeries w 1 1 hu').mul_left K)).congr_fun
        fun k => by
          rw [hg]
          ring
    have sσ : HasSum (fun k => h k * u ^ k) (Real.exp (-σ * Real.log (1 - u))) := by
      have s := hasSum_gaussSeries (σ : ℂ) 1 1 hu'
      have e : exp (-(σ : ℂ) * Real.log (1 - u)) = (Real.exp (-σ * Real.log (1 - u)) : ℂ) := by
        push_cast
        rfl
      rw [gaussSeries_binomial _ hu', e] at s
      refine hasSum_ofReal.1 (s.congr_fun fun k => ?_)
      rw [ofReal_mul, ofReal_pow, eh]
    have small := norm_tsum_mul_pow_le hu.1.le hu.2.le hh0 hK2.le sσ tail
    rw [sg.tsum_eq] at small
    have main : ‖K * gaussSeries w 1 1 u‖ = ‖K‖ * Real.exp (-σ * Real.log (1 - u)) := by
      rw [gaussSeries_binomial _ hu', norm_mul, norm_exp]
      congr 2
      rw [neg_mul, neg_re, re_mul_ofReal, neg_mul]
    have tri := norm_sub_norm_le (K * gaussSeries w 1 1 u) (gaussSeries a b c u)
    rw [norm_sub_rev, main] at tri
    linarith
  -- `(1-u)^{-σ} → ∞`
  have hlim : Tendsto (fun u : ℝ => Real.exp (-σ * Real.log (1 - u))) (𝓝[<] 1) atTop := by
    have h1 : Tendsto (fun u : ℝ => 1 - u) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h : Tendsto (fun u : ℝ => 1 - u) (𝓝 1) (𝓝 0) := by
          simpa using (tendsto_id (x := 𝓝 (1 : ℝ))).const_sub 1
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact sub_pos.2 hu
    exact Real.tendsto_exp_atTop.comp
      ((Real.tendsto_log_nhdsGT_zero.comp h1).const_mul_atBot_of_neg (neg_neg_of_pos hw))
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-∑ k ∈ range N, ‖g k‖)
    (hlim.const_mul_atTop hK2))
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
  rw [← sub_eq_add_neg]
  exact bound u hu
/-- **The solution that is regular at `0` is not regular at `1`**: if none of `a`, `b`, `c` is in
`-ℕ`, the series agrees near `u = 1` with no function that is analytic in `1 - u`. -/
theorem not_eventuallyEq_gaussSeries_comp_one_sub (ha : ∀ k : ℕ, a + k ≠ 0)
    (hb : ∀ k : ℕ, b + k ≠ 0) (hc : ∀ k : ℕ, c + k ≠ 0) {H : ℝ → ℂ} (hH : AnalyticAt ℝ H 0) :
    ¬ gaussSeries a b c =ᶠ[𝓝[<] 1] fun u => H (1 - u) := by
  intro near1
  -- a high derivative of the series is not bounded at `1`
  obtain ⟨m, hm⟩ := exists_nat_gt (-(a + b - c).re)
  have shift : ∀ {x : ℂ}, (∀ k : ℕ, x + k ≠ 0) → ∀ k : ℕ, x + m + k ≠ 0 := fun hx k e =>
    hx (m + k) (by rw [Nat.cast_add, ← add_assoc]; exact e)
  have unbounded := tendsto_norm_gaussSeries_atTop (a := a + m) (b := b + m) (c := c + m)
    (shift ha) (shift hb) (shift hc) (by
      have e : a + m + (b + m) - (c + m) = a + b - c + m := by ring
      rw [e, add_re, natCast_re]
      linarith)
  set κ := ∏ j ∈ range m, (a + j) * (b + j) / (c + j) with hκ
  have hκ0 : κ ≠ 0 := prod_ne_zero_iff.2 fun j _ =>
    div_ne_zero (mul_ne_zero (ha j) (hb j)) (hc j)
  have bounded : Tendsto (fun u => iteratedDeriv m (gaussSeries a b c) u) (𝓝[<] 1)
      (𝓝 ((-1 : ℝ) ^ m • iteratedDeriv m H 0)) := by
    have h2 : Tendsto (fun u : ℝ => 1 - u) (𝓝[<] 1) (𝓝 0) := by
      have : Tendsto (fun u : ℝ => 1 - u) (𝓝 1) (𝓝 0) := by
        simpa using (tendsto_id (x := 𝓝 (1 : ℝ))).const_sub 1
      exact this.mono_left nhdsWithin_le_nhds
    have hc' : ContinuousAt (iteratedDeriv m H) 0 := by
      rw [iteratedDeriv_eq_iterate]
      exact (hH.iterated_deriv m).continuousAt
    refine ((hc'.tendsto.comp h2).const_smul ((-1 : ℝ) ^ m)).congr' ?_
    obtain ⟨δ, hδ, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 near1
    filter_upwards [Ioo_mem_nhdsLT (show δ < 1 from hδ)] with u hu
    have e : gaussSeries a b c =ᶠ[𝓝 u] fun u => H (1 - u) := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with w hw using hsub hw
    rw [e.iteratedDeriv_eq, iteratedDeriv_comp_const_sub]
    rfl
  have : Tendsto (fun u => ‖iteratedDeriv m (gaussSeries a b c) u‖) (𝓝[<] 1) atTop := by
    refine (unbounded.const_mul_atTop (norm_pos_iff.2 hκ0)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
    rw [iteratedDeriv_gaussSeries hc m u (abs_lt.2 ⟨neg_one_lt_zero.trans hu.1, hu.2⟩),
      norm_mul, ← hκ]
  exact not_tendsto_atTop_of_tendsto_nhds bounded.norm this

end PhysicsMath.Mathematics
