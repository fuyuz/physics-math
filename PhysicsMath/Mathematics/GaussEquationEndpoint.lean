module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import PhysicsMath.Mathematics.GaussEquation

/-!
# The hypergeometric series near `u = 1`

If `Re(a + b - c) > 0` and neither `a` nor `b` is in `-ℕ`, the series `₂F₁(a, b; c; u)` is not
bounded as `u → 1⁻`. So a solution of Gauss's equation that is regular at `0` and at `1` has `a` or
`b` in `-ℕ`, and is a polynomial. Pure analysis; no physical assumption is used.

## Main results
- `tendsto_norm_gaussSeries_atTop`
-/

@[expose] public section

open Filter Set Finset Complex
open scoped Topology

namespace PhysicsMath.Mathematics

variable {a b c : ℂ} {u : ℝ}

/-! ### The behaviour at `u = 1` -/

/-- A sequence with `p (k+1) = (1 + ε k) p k`, `∑ |ε k| < ∞`, has a limit, which is not zero. -/
private theorem exists_tendsto_of_ratio {p ε : ℕ → ℂ} (hp : ∀ k, p (k + 1) = (1 + ε k) * p k)
    (h0 : p 0 ≠ 0) (hε : ∀ k, 1 + ε k ≠ 0) (hs : Summable fun k => ‖ε k‖) :
    ∃ K, K ≠ 0 ∧ Tendsto p atTop (𝓝 K) := by
  refine ⟨(∏' k, (1 + ε k)) * p 0, mul_ne_zero (tprod_one_add_ne_zero_of_summable hε hs) h0, ?_⟩
  have e : ∀ n, p n = (∏ k ∈ range n, (1 + ε k)) * p 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [hp, ih, prod_range_succ]; ring
  exact ((multipliable_one_add_of_summable hs).hasProd.tendsto_prod_nat.mul_const (p 0)).congr
    fun n => (e n).symm

private theorem summable_const_div {x : ℂ} {y : ℂ} (C : ℂ) :
    Summable fun k : ℕ => ‖C / ((x + k) * (y + k))‖ := by
  have h : ∀ z : ℂ, ∀ᶠ k : ℕ in atTop, (k : ℝ) / 2 ≤ ‖z + k‖ := by
    intro z
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * ‖z‖)] with k hk
    have := norm_sub_norm_le (k : ℂ) (-z)
    rw [norm_neg, sub_neg_eq_add, add_comm (k : ℂ), Complex.norm_natCast] at this
    linarith
  have hs : Summable fun k : ℕ => 4 * ‖C‖ * (1 / (k : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow.2 one_lt_two).mul_left _
  refine Summable.of_norm_bounded_eventually_nat hs ?_
  filter_upwards [h x, h y, eventually_gt_atTop 0] with k h1 h2 hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [norm_norm, norm_div, norm_mul]
  have := mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
  refine (div_le_div_of_nonneg_left (norm_nonneg C) (by positivity) this).trans_eq ?_
  field_simp
  ring

/-- `∑ (w)_k/k! u^k = (1-u)^{-w}`. -/
private theorem gaussSeries_binomial (w : ℂ) (hu : |u| < 1) :
    gaussSeries w 1 1 u = exp (-w * Real.log (1 - u)) := by
  have hc : ∀ k : ℕ, (1 : ℂ) + k ≠ 0 := fun k => by
    rw [add_comm]
    exact_mod_cast k.succ_ne_zero
  have near : ∀ v ∈ Ioo (-1 : ℝ) 1, HasDerivAt
      (fun v => gaussSeries w 1 1 v * exp (w * Real.log (1 - v))) 0 v := by
    intro v hv
    have hv' : |v| < 1 := abs_lt.2 hv
    have h1 : 1 - v ≠ 0 := (sub_pos.2 hv.2).ne'
    have hlog : HasDerivAt (fun v => w * (Real.log (1 - v) : ℂ)) (w * (-(1 - v)⁻¹ : ℝ)) v := by
      refine ((((hasDerivAt_id v).const_sub 1).log h1).congr_deriv ?_).ofReal_comp.const_mul w
      rw [id_eq, neg_div, one_div]
    refine ((hasDerivAt_gaussSeries hc hv').mul hlog.cexp).congr_deriv ?_
    -- `(1 - v) F' = w F`
    have key : (1 - v : ℂ) * (w * 1 / 1 * gaussSeries (w + 1) (1 + 1) (1 + 1) v)
        = w * gaussSeries w 1 1 v := by
      have h := gaussSeries_equation (a := w) (b := 1) (c := 1) hc hv'
      -- the first order relation, term by term
      have s0 : HasSum (fun k => gaussCoeff w 1 1 k * (v : ℂ) ^ k) (gaussSeries w 1 1 v) :=
        hasSum_gaussSeries _ _ _ hv'
      have s1 : HasSum (fun k : ℕ => ((k : ℂ) + 1) * gaussCoeff w 1 1 (k + 1) * (v : ℂ) ^ k)
          (w * 1 / 1 * gaussSeries (w + 1) (1 + 1) (1 + 1) v) := by
        refine ((hasSum_gaussSeries _ _ _ hv').mul_left _).congr_fun fun k => ?_
        rw [gaussCoeff_shift hc, mul_assoc]
      have s2 : HasSum (fun k : ℕ => (k : ℂ) * gaussCoeff w 1 1 k * (v : ℂ) ^ k)
          (v * (w * 1 / 1 * gaussSeries (w + 1) (1 + 1) (1 + 1) v)) := by
        have h' : HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℂ) * gaussCoeff w 1 1 (k + 1)
              * (v : ℂ) ^ (k + 1))
            (v * (w * 1 / 1 * gaussSeries (w + 1) (1 + 1) (1 + 1) v)) :=
          (s1.mul_left (v : ℂ)).congr_fun fun k => by push_cast; ring
        rw [hasSum_nat_add_iff (f := fun k : ℕ => (k : ℂ) * gaussCoeff w 1 1 k * (v : ℂ) ^ k) 1]
          at h'
        simpa using h'
      have := s1.unique (((s2.add (s0.mul_left w))).congr_fun fun k => by
        have e := gaussCoeff_succ_mul (a := w) (b := 1) hc k
        have h1k : (1 : ℂ) + k ≠ 0 := hc k
        have e' : ((k : ℂ) + 1) * gaussCoeff w 1 1 (k + 1) = (w + k) * gaussCoeff w 1 1 k := by
          refine mul_left_cancel₀ h1k ?_
          linear_combination e
        rw [e']
        ring)
      linear_combination this
    have hv1 : (1 - v : ℂ) ≠ 0 := by exact_mod_cast h1
    push_cast
    field_simp
    linear_combination cexp (w * Real.log (1 - v)) * key
  have const := (isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun v hv => (near v hv).differentiableAt.differentiableWithinAt)
    (fun v hv => (near v hv).deriv)
    (x := u) (y := 0) (abs_lt.1 hu) ⟨neg_one_lt_zero, one_pos⟩
  rw [gaussSeries_zero, sub_zero, Real.log_one, ofReal_zero, mul_zero, exp_zero, mul_one] at const
  rw [neg_mul, exp_neg]
  exact eq_inv_of_mul_eq_one_left const

/-- **Not bounded at `u = 1`**: if `Re(a+b-c) > 0` and none of `a`, `b`, `c`, `a+b-c` is in `-ℕ`,
the series grows without bound. -/
theorem tendsto_norm_gaussSeries_atTop (ha : ∀ k : ℕ, a + k ≠ 0) (hb : ∀ k : ℕ, b + k ≠ 0)
    (hc : ∀ k : ℕ, c + k ≠ 0) (hw : 0 < (a + b - c).re) :
    Tendsto (fun u => ‖gaussSeries a b c u‖) (𝓝[<] 1) atTop := by
  set w := a + b - c with hw'
  set σ : ℝ := w.re with hσ
  have hw0 : ∀ k : ℕ, w + k ≠ 0 := fun k h => by
    have := congrArg re h
    rw [add_re, natCast_re, zero_re, ← hσ] at this
    linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  have hσ0 : ∀ k : ℕ, (σ : ℂ) + k ≠ 0 := fun k h => by
    have := congrArg re h
    rw [add_re, natCast_re, ofReal_re, zero_re] at this
    linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  have h1c : ∀ k : ℕ, (1 : ℂ) + k ≠ 0 := fun k => by
    rw [add_comm]
    exact_mod_cast k.succ_ne_zero
  have e0 := gaussCoeff_ne_zero hw0 h1c h1c
  have e1 := gaussCoeff_ne_zero hσ0 h1c h1c
  have step : ∀ (x : ℂ) (k : ℕ), gaussCoeff x 1 1 (k + 1)
      = (x + k) / (k + 1) * gaussCoeff x 1 1 k := fun x k => by
    have h1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast k.succ_ne_zero
    rw [gaussCoeff, add_comm (1 : ℂ) k]
    field_simp
  -- `d = f / e` has a limit `K ≠ 0`
  obtain ⟨K, hK, hd⟩ : ∃ K, K ≠ 0
      ∧ Tendsto (fun k => gaussCoeff a b c k / gaussCoeff w 1 1 k) atTop (𝓝 K) := by
    have eps : ∀ k : ℕ, 1 + (a * b - c * w) / ((c + k) * (w + k))
        = (a + k) * (b + k) / ((c + k) * (w + k)) := fun k => by
      have h1 := hc k
      have h2 := hw0 k
      field_simp
      rw [hw']
      ring
    refine exists_tendsto_of_ratio (ε := fun k => (a * b - c * w) / ((c + k) * (w + k)))
      (fun k => ?_) (by simp [gaussCoeff]) (fun k => ?_) (summable_const_div _)
    · have h1 := hc k
      have h2 := hw0 k
      have h3 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast k.succ_ne_zero
      have h4 := e0 k
      rw [eps, step, gaussCoeff]
      field_simp
    · rw [eps]
      exact div_ne_zero (mul_ne_zero (ha k) (hb k)) (mul_ne_zero (hc k) (hw0 k))
  -- `|e| / e_σ` is bounded
  obtain ⟨C, hC0, hC⟩ : ∃ C, 0 < C ∧ ∀ k, ‖gaussCoeff w 1 1 k‖ ≤ C * ‖gaussCoeff σ 1 1 k‖ := by
    set q : ℕ → ℂ := fun k => ((‖gaussCoeff w 1 1 k‖ / ‖gaussCoeff σ 1 1 k‖ : ℝ) : ℂ) with hq
    set δ : ℕ → ℝ := fun k => ‖w + k‖ / (σ + k) - 1 with hδ
    have hσk : ∀ k : ℕ, 0 < σ + k := fun k => by
      linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    have hnorm : ∀ k : ℕ, σ + k ≤ ‖w + k‖ := fun k => by
      have := re_le_norm (w + k)
      rwa [add_re, natCast_re] at this
    have hδ0 : ∀ k, 0 ≤ δ k := fun k => by
      rw [hδ]
      exact sub_nonneg.2 ((one_le_div (hσk k)).2 (hnorm k))
    have hδ1 : ∀ k, δ k ≤ ‖((w.im : ℂ) ^ 2) / (((σ : ℂ) + k) * ((σ : ℂ) + k))‖ := by
      intro k
      have hsq : ‖w + k‖ ^ 2 = (σ + k) ^ 2 + w.im ^ 2 := by
        rw [Complex.sq_norm, normSq_apply, add_re, add_im, natCast_re, natCast_im, add_zero, hσ]
        ring
      have e : ‖((w.im : ℂ) ^ 2) / (((σ : ℂ) + k) * ((σ : ℂ) + k))‖ = w.im ^ 2 / (σ + k) ^ 2 := by
        have : ((σ : ℂ) + k) = ((σ + k : ℝ) : ℂ) := by push_cast; rfl
        rw [this, norm_div, norm_mul, norm_pow, norm_real, norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, sq_abs, abs_of_pos (hσk k), ← pow_two]
      rw [e]
      change ‖w + k‖ / (σ + k) - 1 ≤ _
      have h1 := hσk k
      have h2 := hnorm k
      have h3 : ‖w + k‖ / (σ + k) - 1 = (‖w + k‖ - (σ + k)) / (σ + k) := by
        field_simp
      have h4 : (‖w + k‖ - (σ + k)) * (σ + k) ≤ w.im ^ 2 := by
        have := mul_le_mul_of_nonneg_left (add_le_add h2 (le_refl (σ + k)))
          (sub_nonneg.2 h2)
        have h5 := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (a := σ + k) (norm_nonneg
          (w + k))) (sub_nonneg.2 h2)
        linear_combination h5 + hsq
      rw [h3, div_le_div_iff₀ h1 (pow_pos h1 2), pow_two (σ + k), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h4 h1.le
    obtain ⟨L, -, hL⟩ : ∃ L, L ≠ 0 ∧ Tendsto q atTop (𝓝 L) := by
      refine exists_tendsto_of_ratio (ε := fun k => (δ k : ℂ)) (fun k => ?_) ?_ (fun k => ?_)
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
          (summable_const_div (x := (σ : ℂ)) (y := σ) ((w.im : ℂ) ^ 2)))
      · have h1 : (1 : ℂ) + (δ k : ℂ) = ((‖w + k‖ / (σ + k) : ℝ) : ℂ) := by
          rw [hδ]
          push_cast
          ring
        rw [h1, hq]
        dsimp only
        rw [← ofReal_mul, step, step, norm_mul, norm_mul, norm_div, norm_div]
        congr 1
        have h2 : ‖(σ : ℂ) + k‖ = σ + k := by
          rw [show ((σ : ℂ) + k) = ((σ + k : ℝ) : ℂ) by push_cast; rfl, norm_real,
            Real.norm_of_nonneg (hσk k).le]
        have h3 : ‖(k : ℂ) + 1‖ ≠ 0 := norm_ne_zero_iff.2 (by exact_mod_cast k.succ_ne_zero)
        have h4 := norm_ne_zero_iff.2 (e1 k)
        have h5 := (hσk k).ne'
        rw [h2]
        field_simp
      · simp [hq, gaussCoeff]
      · exact_mod_cast (show (1 : ℝ) + δ k ≠ 0 by linarith [hδ0 k])
      · rw [norm_real, Real.norm_of_nonneg (hδ0 k)]
        exact hδ1 k
    obtain ⟨C, hC⟩ := hL.norm.bddAbove_range
    refine ⟨max C 1, lt_max_of_lt_right one_pos, fun k => ?_⟩
    have h := (hC ⟨k, rfl⟩).trans (le_max_left C 1)
    rw [hq] at h
    dsimp only at h
    rw [norm_real, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)),
      div_le_iff₀ (norm_pos_iff.2 (e1 k))] at h
    exact h
  -- `e_σ` is positive
  have pos : ∀ k, ‖gaussCoeff σ 1 1 k‖ = (gaussCoeff σ 1 1 k).re
      ∧ gaussCoeff σ 1 1 k = ((gaussCoeff σ 1 1 k).re : ℂ) := by
    have h : ∀ k, ∃ r : ℝ, 0 ≤ r ∧ gaussCoeff σ 1 1 k = r := by
      intro k
      induction k with
      | zero => exact ⟨1, zero_le_one, by simp [gaussCoeff]⟩
      | succ k ih =>
        obtain ⟨r, hr, e⟩ := ih
        refine ⟨(σ + k) / (k + 1) * r, mul_nonneg (div_nonneg ?_ (by positivity)) hr, ?_⟩
        · linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
        · rw [step, e]
          push_cast
          ring
    intro k
    obtain ⟨r, hr, e⟩ := h k
    rw [e, norm_real, Real.norm_of_nonneg hr, ofReal_re]
    exact ⟨rfl, rfl⟩
  -- the main term and the rest
  have hK2 : 0 < ‖K‖ / 2 := half_pos (norm_pos_iff.2 hK)
  set η := ‖K‖ / 2 / C with hη
  have hη0 : 0 < η := div_pos hK2 hC0
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 hd) η hη0)
  set g : ℕ → ℂ := fun k => gaussCoeff a b c k - K * gaussCoeff w 1 1 k with hg
  set B := ∑ k ∈ range N, ‖g k‖ with hB
  have tail : ∀ k, N ≤ k → ‖g k‖ ≤ ‖K‖ / 2 * (gaussCoeff σ 1 1 k).re := by
    intro k hk
    have h := (hN k hk).le
    rw [dist_eq_norm] at h
    have e : g k = (gaussCoeff a b c k / gaussCoeff w 1 1 k - K) * gaussCoeff w 1 1 k := by
      rw [hg]
      dsimp only
      rw [sub_mul, div_mul_cancel₀ _ (e0 k)]
    rw [e, norm_mul, ← (pos k).1]
    refine (mul_le_mul h (hC k) (norm_nonneg _) hη0.le).trans_eq ?_
    rw [hη]
    field_simp
  have bound : ∀ u ∈ Ioo (0 : ℝ) 1,
      ‖K‖ / 2 * Real.exp (-σ * Real.log (1 - u)) - B ≤ ‖gaussSeries a b c u‖ := by
    intro u hu
    have hu' : |u| < 1 := abs_lt.2 ⟨by linarith [hu.1], hu.2⟩
    have sf := hasSum_gaussSeries a b c hu'
    have se := (hasSum_gaussSeries w 1 1 hu').mul_left K
    have sg : HasSum (fun k => g k * (u : ℂ) ^ k)
        (gaussSeries a b c u - K * gaussSeries w 1 1 u) :=
      (sf.sub se).congr_fun fun k => by
        rw [hg]
        ring
    have sσ : HasSum (fun k => (gaussCoeff σ 1 1 k).re * u ^ k)
        (Real.exp (-σ * Real.log (1 - u))) := by
      have h := hasSum_gaussSeries (σ : ℂ) 1 1 hu'
      rw [gaussSeries_binomial _ hu'] at h
      have e : exp (-(σ : ℂ) * Real.log (1 - u)) = (Real.exp (-σ * Real.log (1 - u)) : ℂ) := by
        push_cast
        rfl
      rw [e] at h
      refine hasSum_ofReal.1 (h.congr_fun fun k => ?_)
      rw [ofReal_mul, ofReal_pow, ← (pos k).2]
    have small : ‖gaussSeries a b c u - K * gaussSeries w 1 1 u‖
        ≤ B + ‖K‖ / 2 * Real.exp (-σ * Real.log (1 - u)) := by
      have hs : Summable fun k => (if k < N then ‖g k‖ else 0)
          + ‖K‖ / 2 * ((gaussCoeff σ 1 1 k).re * u ^ k) :=
        (summable_of_ne_finset_zero (s := range N) fun k hk => by
          rw [Finset.mem_range] at hk
          exact ite_eq_right hk).add (sσ.summable.mul_left _)
      have le : ∀ k, ‖g k * (u : ℂ) ^ k‖ ≤ (if k < N then ‖g k‖ else 0)
          + ‖K‖ / 2 * ((gaussCoeff σ 1 1 k).re * u ^ k) := by
        intro k
        have hre : 0 ≤ (gaussCoeff σ 1 1 k).re := (pos k).1 ▸ norm_nonneg _
        have huk : u ^ k ≤ 1 := pow_le_one₀ hu.1.le hu.2.le
        have h0 : 0 ≤ ‖K‖ / 2 * ((gaussCoeff σ 1 1 k).re * u ^ k) :=
          mul_nonneg hK2.le (mul_nonneg hre (pow_nonneg hu.1.le _))
        rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hu.1.le]
        split
        · exact le_add_of_le_of_nonneg (mul_le_of_le_one_right (norm_nonneg _) huk) h0
        · rw [zero_add, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (tail k (not_lt.1 ‹_›)) (pow_nonneg hu.1.le _)
      rw [← sg.tsum_eq]
      refine (tsum_of_norm_bounded hs.hasSum le).trans_eq ?_
      rw [Summable.tsum_add (summable_of_ne_finset_zero (s := range N) fun k hk => by
          rw [Finset.mem_range] at hk
          exact ite_eq_right hk) (sσ.summable.mul_left _), tsum_mul_left, sσ.tsum_eq,
        tsum_eq_sum (s := range N) fun k hk => by
          rw [Finset.mem_range] at hk
          exact ite_eq_right hk,
        sum_congr rfl fun k hk => ite_eq_left (Finset.mem_range.1 hk)]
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
    have h2 := Real.tendsto_log_nhdsGT_zero.comp h1
    refine Real.tendsto_exp_atTop.comp ?_
    have := h2.const_mul_atBot_of_neg (neg_neg_of_pos hw)
    exact this
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-B)
    (hlim.const_mul_atTop hK2))
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
  rw [← sub_eq_add_neg]
  exact bound u hu

end PhysicsMath.Mathematics
