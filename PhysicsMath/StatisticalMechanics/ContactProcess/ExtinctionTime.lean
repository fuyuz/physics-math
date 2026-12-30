module

public import PhysicsMath.StatisticalMechanics.ContactProcess.CompleteGraph
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SumIntegralComparisons

/-!
# Above threshold the infection persists for an exponentially long time

For `lam > 1` the mean time to extinction of the contact process on the complete graph grows like
`e^{N (log lam - 1 + 1/lam)}`. The infection dies out in the end with probability one, but in a
large system only after a time that no one can wait for. This is what replaces the phase
transition in a finite system.

## Physical assumptions
- The contact process on the complete graph (`ContactProcess/CompleteGraph.lean`).

## Main results
- `tendsto_log_meanExtinctionTime_div`: `(1/N) log T_N → log lam - 1 + 1/lam` for `lam > 1`
- `log_add_inv_sub_one_pos`: the rate is positive

## References
- T. E. Harris, *Contact interactions on a lattice*, Ann. Probab. **2**, 969 (1974)
-/

@[expose] public section

open Finset Filter Topology Real

namespace PhysicsMath.StatisticalMechanics.ContactProcess

variable {N : ℕ} {lam : ℝ}

/-- The growth rate `log lam - 1 + 1/lam` is positive for `lam > 1`. -/
theorem log_add_inv_sub_one_pos (h : 1 < lam) : 0 < log lam - 1 + lam⁻¹ := by
  have h0 : 0 < lam := one_pos.trans h
  have := log_lt_sub_one_of_pos (inv_pos.2 h0) (inv_lt_one_of_one_lt₀ h).ne
  rw [log_inv] at this
  linarith

/-- The largest of the products in `T_N`: all factors `lam (N - i)/N` that exceed `1`. -/
private noncomputable def peak (N : ℕ) (lam : ℝ) (m : ℕ) : ℝ :=
  ∏ i ∈ Ico 1 (m + 1), lam * ((N : ℝ) - i) / N

/-- The number of factors that exceed `1`. -/
private noncomputable def peakIndex (N : ℕ) (lam : ℝ) : ℕ := ⌊(N : ℝ) * (1 - lam⁻¹)⌋₊

private theorem peakIndex_le (h : 1 < lam) (N : ℕ) :
    (peakIndex N lam : ℝ) ≤ N * (1 - lam⁻¹) :=
  Nat.floor_le (mul_nonneg (Nat.cast_nonneg _)
    (sub_nonneg.2 (inv_lt_one_of_one_lt₀ h).le))

private theorem peakIndex_lt (h : 1 < lam) (hN : N ≠ 0) : peakIndex N lam < N := by
  have h1 := peakIndex_le h N
  have h2 : (N : ℝ) * (1 - lam⁻¹) < N := by
    have h0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    exact mul_lt_of_lt_one_right h0 (sub_lt_self _ (inv_pos.2 (one_pos.trans h)))
  exact_mod_cast h1.trans_lt h2

/-- A factor is at least `1` exactly up to the peak index. -/
private theorem one_le_factor_iff (h : 1 < lam) (hN : N ≠ 0) (i : ℕ) :
    1 ≤ lam * ((N : ℝ) - i) / N ↔ i ≤ peakIndex N lam := by
  have h0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hl : 0 < lam := one_pos.trans h
  rw [peakIndex, Nat.le_floor_iff (mul_nonneg h0.le
    (sub_nonneg.2 (inv_lt_one_of_one_lt₀ h).le)), one_le_div h0, mul_one_sub, ← div_eq_mul_inv,
    le_sub_comm, div_le_iff₀' hl]

private theorem factor_pos (h : 1 < lam) {i : ℕ} (hi : i < N) :
    0 < lam * ((N : ℝ) - i) / N := by
  have : (i : ℝ) < N := by exact_mod_cast hi
  exact div_pos (mul_pos (one_pos.trans h) (sub_pos.2 this))
    ((Nat.cast_nonneg i).trans_lt this)

private theorem peak_pos (h : 1 < lam) (hN : N ≠ 0) : 0 < peak N lam (peakIndex N lam) :=
  prod_pos fun i hi => factor_pos h (by
    have := peakIndex_lt h hN
    rw [mem_Ico] at hi
    omega)

/-- Every product in `T_N` is at most the peak. -/
private theorem prod_le_peak (h : 1 < lam) (hN : N ≠ 0) {k j : ℕ} (hk : 1 ≤ k) (hj : j ≤ N) :
    ∏ i ∈ Ico k j, lam * ((N : ℝ) - i) / N ≤ peak N lam (peakIndex N lam) := by
  set f : ℕ → ℝ := fun i => lam * ((N : ℝ) - i) / N with hf
  set m := peakIndex N lam with hm
  have hf0 : ∀ i, i ≤ N → 0 ≤ f i := fun i hi =>
    div_nonneg (mul_nonneg (one_pos.trans h).le (sub_nonneg.2 (by exact_mod_cast hi)))
      (Nat.cast_nonneg _)
  have hmN := peakIndex_lt h hN
  -- Drop the factors below `1`, then add all factors above `1`.
  have h1 : ∏ i ∈ Ico k j, f i ≤ ∏ i ∈ (Ico k j).filter (· ≤ m), f i := by
    rw [← prod_filter_mul_prod_filter_not (Ico k j) (· ≤ m)]
    refine mul_le_of_le_one_right (prod_nonneg fun i hi => hf0 i ?_)
      (prod_le_one₀ (fun i hi => hf0 i ?_) fun i hi => ?_)
    · rw [mem_filter, mem_Ico] at hi; omega
    · rw [mem_filter, mem_Ico] at hi; omega
    · rw [mem_filter] at hi
      exact le_of_lt (not_le.1 fun h1 => hi.2 ((one_le_factor_iff h hN i).1 h1))
  refine h1.trans ?_
  have hsub : (Ico k j).filter (· ≤ m) ⊆ Ico 1 (m + 1) := fun i hi => by
    rw [mem_filter, mem_Ico] at hi
    rw [mem_Ico]
    omega
  have hone : ∀ i ∈ Ico 1 (m + 1), 1 ≤ f i := fun i hi => by
    rw [mem_Ico] at hi
    exact (one_le_factor_iff h hN i).2 (by omega)
  rw [peak, ← prod_sdiff hsub]
  refine le_mul_of_one_le_left (prod_nonneg fun i hi => ?_) ?_
  · exact zero_le_one.trans (hone i (hsub hi))
  · exact one_le_prod₀ fun i hi => hone i (mem_sdiff.1 hi).1

private theorem peak_div_le (h : 1 < lam) (hN : N ≠ 0) :
    peak N lam (peakIndex N lam) / N ≤ meanExtinctionTime N lam := by
  set m := peakIndex N lam with hm
  have hmN := peakIndex_lt h hN
  have hlam := (one_pos.trans h).le
  have hfac : ∀ i ≤ N, 0 ≤ lam * ((N : ℝ) - i) / N := fun i hi =>
    div_nonneg (mul_nonneg hlam (sub_nonneg.2 (by exact_mod_cast hi))) (Nat.cast_nonneg _)
  have h1 : ((m + 1 : ℕ) : ℝ)⁻¹ * peak N lam m ≤ extinctionStep N lam 1 := by
    refine single_le_sum (f := fun j : ℕ => (j : ℝ)⁻¹ * ∏ i ∈ Ico 1 j, lam * ((N : ℝ) - i) / N)
      (fun j hj => ?_) (mem_Ico.2 ⟨by omega, by omega⟩)
    refine mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (prod_nonneg fun i hi => hfac i ?_)
    rw [mem_Ico] at hi hj
    omega
  have h2 : extinctionStep N lam 1 ≤ meanExtinctionTime N lam :=
    single_le_sum (fun k _ => extinctionStep_nonneg hlam k) (mem_Ico.2 ⟨le_rfl, by omega⟩)
  refine le_trans ?_ (h1.trans h2)
  rw [div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) ?_) (peak_pos h hN).le
  exact_mod_cast hmN

private theorem le_sq_mul_peak (h : 1 < lam) (hN : N ≠ 0) :
    meanExtinctionTime N lam ≤ (N : ℝ) ^ 2 * peak N lam (peakIndex N lam) := by
  have hpos := (peak_pos h hN).le
  have hS : ∀ k ∈ Ico 1 (N + 1),
      extinctionStep N lam k ≤ (N : ℝ) * peak N lam (peakIndex N lam) := fun k hk => by
    rw [mem_Ico] at hk
    refine (sum_le_card_nsmul _ _ (peak N lam (peakIndex N lam)) fun j hj => ?_).trans ?_
    · rw [mem_Ico] at hj
      have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hk.1.trans hj.1
      exact (mul_le_mul (inv_le_one_of_one_le₀ hj1) (prod_le_peak h hN hk.1 (by omega))
        (prod_nonneg fun i hi => by
          rw [mem_Ico] at hi
          exact (factor_pos h (by omega : i < N)).le) zero_le_one).trans_eq (one_mul _)
    · rw [nsmul_eq_mul, Nat.card_Ico]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : N + 1 - k ≤ N)) hpos
  refine (sum_le_card_nsmul _ _ _ hS).trans_eq ?_
  rw [nsmul_eq_mul, Nat.card_Ico, Nat.add_sub_cancel]
  ring

/-- The logarithm of the peak is a Riemann sum of `log (lam (1 - x))`. -/
private theorem log_peak_bounds (h : 1 < lam) (hN : N ≠ 0) :
    (N : ℝ) * (∫ x in (0 : ℝ)..(peakIndex N lam / N), log (lam * (1 - x))) - log lam
        ≤ log (peak N lam (peakIndex N lam)) ∧
      log (peak N lam (peakIndex N lam))
        ≤ (N : ℝ) * ∫ x in (0 : ℝ)..(peakIndex N lam / N), log (lam * (1 - x)) := by
  set m := peakIndex N lam with hm
  have hmN := peakIndex_lt h hN
  have h0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hl : 0 < lam := one_pos.trans h
  set g : ℝ → ℝ := fun t => log (lam * (1 - t / N)) with hg
  have hanti : AntitoneOn g (Set.Icc 0 (0 + (m : ℝ))) := by
    intro a _ b hb hab
    rw [zero_add] at hb
    have hbN : b / N < 1 := by
      rw [div_lt_one h0]
      exact hb.2.trans_lt (by exact_mod_cast hmN)
    exact log_le_log (mul_pos hl (sub_pos.2 hbN)) (by gcongr)
  have hint : ∫ t in (0 : ℝ)..(0 + (m : ℝ)), g t
      = (N : ℝ) * ∫ x in (0 : ℝ)..(m / N), log (lam * (1 - x)) := by
    rw [zero_add, hg,
      intervalIntegral.integral_comp_div (fun x => log (lam * (1 - x))) h0.ne', zero_div,
      smul_eq_mul]
  have hlog : log (peak N lam m) = ∑ i ∈ range m, g (0 + ((i + 1 : ℕ) : ℝ)) := by
    rw [peak, log_prod fun i hi => (factor_pos h (by rw [mem_Ico] at hi; omega)).ne',
      sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine sum_congr rfl fun i _ => ?_
    rw [hg, add_comm 1 i, zero_add]
    exact congrArg log (by field_simp)
  have hlower := hanti.integral_le_sum
  have hupper := hanti.sum_le_integral
  rw [hint] at hlower hupper
  refine ⟨?_, hlog ▸ hupper⟩
  -- The two sums differ by the first and the last value.
  have hshift : ∑ i ∈ range m, g (0 + (i : ℝ)) + g m
      = ∑ i ∈ range m, g (0 + ((i + 1 : ℕ) : ℝ)) + g 0 := by
    have h1 := sum_range_succ' (fun i : ℕ => g (0 + (i : ℝ))) m
    have h2 := sum_range_succ (fun i : ℕ => g (0 + (i : ℝ))) m
    simp only [zero_add, Nat.cast_zero] at h1 h2 ⊢
    rw [← h2, h1]
  have hg0 : g 0 = log lam := by simp [hg]
  have hgm : 0 ≤ g m := by
    refine log_nonneg ?_
    have := (one_le_factor_iff h hN m).2 le_rfl
    exact this.trans_eq (by field_simp)
  linarith

private theorem integral_log_rate (h : 1 < lam) :
    ∫ x in (0 : ℝ)..(1 - lam⁻¹), log (lam * (1 - x)) = log lam - 1 + lam⁻¹ := by
  have hl : 0 < lam := one_pos.trans h
  have hi : (0 : ℝ) < lam⁻¹ := inv_pos.2 hl
  rw [intervalIntegral.integral_comp_sub_left (fun u => log (lam * u)), sub_sub_cancel, sub_zero,
    intervalIntegral.integral_comp_mul_left log hl.ne', mul_inv_cancel₀ hl.ne', mul_one,
    integral_log, log_one, smul_eq_mul]
  field_simp
  ring

/-- **The mean time to extinction grows exponentially above threshold**:
`(1/N) log T_N → log lam - 1 + 1/lam` for `lam > 1`. -/
theorem tendsto_log_meanExtinctionTime_div (h : 1 < lam) :
    Tendsto (fun N : ℕ => log (meanExtinctionTime N lam) / N) atTop
      (𝓝 (log lam - 1 + lam⁻¹)) := by
  set F : ℝ → ℝ := fun y => ∫ x in (0 : ℝ)..y, log (lam * (1 - x)) with hF
  set a : ℝ := 1 - lam⁻¹ with ha
  have hl : 0 < lam := one_pos.trans h
  have ha1 : a < 1 := sub_lt_self _ (inv_pos.2 hl)
  have ha0 : 0 ≤ a := sub_nonneg.2 (inv_lt_one_of_one_lt₀ h).le
  -- The integral is continuous below `1`.
  have hcont : ContinuousAt F a := by
    set b : ℝ := (a + 1) / 2 with hb
    have hab : a < b := by rw [hb]; linarith
    have hb1 : b < 1 := by rw [hb]; linarith
    have hint : IntervalIntegrable (fun x => log (lam * (1 - x))) MeasureTheory.volume (-1) b := by
      refine ContinuousOn.intervalIntegrable ?_
      refine ContinuousOn.log (by fun_prop) fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith)] at hx
      exact (mul_pos hl (sub_pos.2 (hx.2.trans_lt hb1))).ne'
    have := intervalIntegral.continuousOn_primitive_interval' hint
      (show (0 : ℝ) ∈ Set.uIcc (-1) b by
        rw [Set.uIcc_of_le (by linarith)]
        exact ⟨by norm_num, by linarith⟩)
    refine this.continuousAt ?_
    rw [Set.uIcc_of_le (by linarith)]
    exact Icc_mem_nhds (by linarith) hab
  have hm : Tendsto (fun N : ℕ => (peakIndex N lam : ℝ) / N) atTop (𝓝 a) := by
    have := (tendsto_nat_floor_mul_div_atTop (R := ℝ) ha0).comp tendsto_natCast_atTop_atTop
    refine this.congr fun N => ?_
    rw [Function.comp, peakIndex, mul_comm]
  have hFm := hcont.tendsto.comp hm
  have hval : F a = log lam - 1 + lam⁻¹ := integral_log_rate h
  rw [hval] at hFm
  have hlogN : Tendsto (fun N : ℕ => log N / N) atTop (𝓝 0) := by
    have := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    exact this
  have hconst : Tendsto (fun N : ℕ => log lam / N) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hlow : Tendsto (fun N : ℕ => F (peakIndex N lam / N) - log lam / N - log N / N) atTop
      (𝓝 (log lam - 1 + lam⁻¹)) := by
    simpa using (hFm.sub hconst).sub hlogN
  have hupp : Tendsto (fun N : ℕ => F (peakIndex N lam / N) + 2 * (log N / N)) atTop
      (𝓝 (log lam - 1 + lam⁻¹)) := by
    simpa using hFm.add (hlogN.const_mul 2)
  -- Sandwich `log T_N` between the logarithm of the peak and a polynomial factor.
  have key : ∀ N : ℕ, N ≠ 0 →
      F (peakIndex N lam / N) - log lam / N - log N / N ≤ log (meanExtinctionTime N lam) / N ∧
        log (meanExtinctionTime N lam) / N ≤ F (peakIndex N lam / N) + 2 * (log N / N) := by
    intro N hN
    have h0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    have hp := peak_pos h hN
    obtain ⟨hb1, hb2⟩ := log_peak_bounds h hN
    have hT : 0 < meanExtinctionTime N lam := (div_pos hp h0).trans_le (peak_div_le h hN)
    have h1 := log_le_log (div_pos hp h0) (peak_div_le h hN)
    rw [log_div hp.ne' h0.ne'] at h1
    have h2 := log_le_log hT (le_sq_mul_peak h hN)
    rw [log_mul (pow_ne_zero 2 h0.ne') hp.ne', log_pow, Nat.cast_ofNat] at h2
    constructor
    · rw [le_div_iff₀ h0, sub_mul, sub_mul, div_mul_cancel₀ _ h0.ne', div_mul_cancel₀ _ h0.ne',
        mul_comm]
      exact (sub_le_sub_right hb1 _).trans h1
    · rw [div_le_iff₀ h0, add_mul, mul_assoc, div_mul_cancel₀ _ h0.ne',
        mul_comm (F _), add_comm]
      exact h2.trans (add_le_add_right hb2 _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
  · filter_upwards [eventually_ne_atTop 0] with N hN using (key N hN).1
  · filter_upwards [eventually_ne_atTop 0] with N hN using (key N hN).2

end PhysicsMath.StatisticalMechanics.ContactProcess
