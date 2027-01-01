module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import PhysicsMath.Mathematics.ExponentialIntegralLog

/-!
# A sum of tails of Gamma distributions

`T_k(η) = (1/k!) ∫_{(k+1)²/η}^∞ e^{-Q} Q^{k-1} dQ`, `k = 0, 1, 2, …`. The series `∑ T_k(η)`
converges, and `∑ T_k(η) - 2 log η → 0` for `η → ∞`.

The term `k = 0` is an exponential integral, `log η - γ + o(1)`. For `k = j + 1` the term is
`P_j/(j+1)`, where `P_j` is the probability that a variable with the density `e^{-Q}Q^j/j!`
(mean and variance `j + 1`) exceeds `(j+2)²/η`. Markov's and Chebyshev's inequalities show that
`P_j` is close to `1` for `j + 2` well below `η` and close to `0` for `j + 2` well above, so the
sum is that of `1/(j+1)` up to `j + 2 ≤ η`, which is `log η + γ + o(1)`.

## Main results
- `summable_gammaThreshold`
- `tendsto_tsum_gammaThreshold_sub_two_log`
-/

@[expose] public section

open Real MeasureTheory Set Filter
open scoped Topology Nat

namespace PhysicsMath.Mathematics

/-- `(1/k!) ∫_{(k+1)²/η}^∞ e^{-Q} Q^{k-1} dQ`. -/
noncomputable def gammaThreshold (η : ℝ) (k : ℕ) : ℝ :=
  (k ! : ℝ)⁻¹ * ∫ Q in Ioi (((k : ℝ) + 1) ^ 2 / η), exp (-Q) * Q ^ ((k : ℤ) - 1)

private theorem integrableOn_exp_neg_mul_pow (k : ℕ) :
    IntegrableOn (fun Q => exp (-Q) * Q ^ k) (Ioi 0) := by
  refine (GammaIntegral_convergent (s := k + 1) (by positivity)).congr_fun (fun Q _ => ?_)
    measurableSet_Ioi
  simp only [add_sub_cancel_right, rpow_natCast]

private theorem integral_exp_neg_mul_pow (k : ℕ) :
    ∫ Q in Ioi (0 : ℝ), exp (-Q) * Q ^ k = (k ! : ℝ) := by
  rw [← Gamma_nat_eq_factorial, Gamma_eq_integral (by positivity)]
  simp only [add_sub_cancel_right, rpow_natCast]

/-- The variance of the Gamma distribution. -/
private theorem integral_sq_sub_mul (j : ℕ) :
    IntegrableOn (fun Q => (Q - (j + 1)) ^ 2 * (exp (-Q) * Q ^ j)) (Ioi 0) ∧
      ∫ Q in Ioi (0 : ℝ), (Q - (j + 1)) ^ 2 * (exp (-Q) * Q ^ j) = ((j : ℝ) + 1) * (j ! : ℝ) := by
  have e : (fun Q : ℝ => (Q - (j + 1)) ^ 2 * (exp (-Q) * Q ^ j))
      = fun Q => exp (-Q) * Q ^ (j + 2) - 2 * (j + 1) * (exp (-Q) * Q ^ (j + 1))
        + (j + 1) ^ 2 * (exp (-Q) * Q ^ j) := funext fun Q => by ring
  have h2 := integrableOn_exp_neg_mul_pow (j + 2)
  have h1 := (integrableOn_exp_neg_mul_pow (j + 1)).const_mul (2 * ((j : ℝ) + 1))
  have h0 := (integrableOn_exp_neg_mul_pow j).const_mul (((j : ℝ) + 1) ^ 2)
  have h12 : IntegrableOn (fun Q => exp (-Q) * Q ^ (j + 2)
      - 2 * (j + 1) * (exp (-Q) * Q ^ (j + 1))) (Ioi 0) := h2.sub h1
  rw [e]
  refine ⟨h12.add h0, ?_⟩
  rw [integral_add h12 h0, integral_sub h2 h1, integral_const_mul, integral_const_mul,
    integral_exp_neg_mul_pow, integral_exp_neg_mul_pow, integral_exp_neg_mul_pow,
    Nat.factorial_succ (j + 1), Nat.factorial_succ j]
  push_cast
  ring

/-- **Chebyshev's inequality** for a set that stays away from the mean. -/
private theorem integral_le_of_dist {j : ℕ} {s : Set ℝ} (hs : MeasurableSet s) (hs0 : s ⊆ Ioi 0)
    {d : ℝ} (hd : 0 < d) (h : ∀ Q ∈ s, d ≤ |Q - (j + 1)|) :
    (j ! : ℝ)⁻¹ * ∫ Q in s, exp (-Q) * Q ^ j ≤ (j + 1) / d ^ 2 := by
  have hj : (0 : ℝ) < j ! := Nat.cast_pos.2 (Nat.factorial_pos j)
  obtain ⟨hv, hvv⟩ := integral_sq_sub_mul j
  have h0 : ∀ Q ∈ Ioi (0 : ℝ), 0 ≤ exp (-Q) * Q ^ j := fun Q hQ =>
    mul_nonneg (exp_pos _).le (pow_nonneg (le_of_lt hQ) j)
  have h1 : d ^ 2 * ∫ Q in s, exp (-Q) * Q ^ j ≤ ((j : ℝ) + 1) * (j ! : ℝ) := by
    rw [← hvv, ← integral_const_mul]
    refine (setIntegral_mono_on (((integrableOn_exp_neg_mul_pow j).mono_set hs0).const_mul _)
      (hv.mono_set hs0) hs fun Q hQ => ?_).trans
      (setIntegral_mono_set hv ?_ (Eventually.of_forall hs0))
    · refine mul_le_mul_of_nonneg_right ?_ (h0 Q (hs0 hQ))
      rw [← sq_abs (Q - _)]
      exact pow_le_pow_left₀ hd.le (h Q hQ) 2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with Q hQ
      exact mul_nonneg (sq_nonneg _) (h0 Q hQ)
  rw [inv_mul_eq_div, div_le_div_iff₀ hj (pow_pos hd 2), mul_comm]
  exact h1

/-- The probability that the variable of mean `j + 1` exceeds `(j+2)²/η`. -/
private noncomputable def tail (η : ℝ) (j : ℕ) : ℝ :=
  (j ! : ℝ)⁻¹ * ∫ Q in Ioi (((j : ℝ) + 2) ^ 2 / η), exp (-Q) * Q ^ j

private theorem gammaThreshold_succ (η : ℝ) (j : ℕ) :
    gammaThreshold η (j + 1) = tail η j / (j + 1) := by
  have e1 : ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) := by omega
  have e2 : (((j + 1 : ℕ) : ℝ) + 1) = (j : ℝ) + 2 := by
    push_cast
    ring
  rw [gammaThreshold, tail, e1, e2, Nat.factorial_succ]
  simp only [zpow_natCast]
  push_cast
  rw [mul_inv]
  ring

private theorem one_sub_tail {η : ℝ} (hη : 0 < η) (j : ℕ) :
    1 - tail η j = (j ! : ℝ)⁻¹ * ∫ Q in Ioc 0 (((j : ℝ) + 2) ^ 2 / η), exp (-Q) * Q ^ j := by
  have ha : (0 : ℝ) ≤ ((j : ℝ) + 2) ^ 2 / η := div_nonneg (sq_nonneg _) hη.le
  have hj : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
  have h := integrableOn_exp_neg_mul_pow j
  have hs := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (h.mono_set Ioc_subset_Ioi_self) (h.mono_set (Ioi_subset_Ioi ha))
  rw [Ioc_union_Ioi_eq_Ioi ha, integral_exp_neg_mul_pow] at hs
  rw [tail, eq_comm, eq_sub_iff_add_eq, ← mul_add, ← hs, inv_mul_cancel₀ hj]

private theorem tail_nonneg {η : ℝ} (hη : 0 < η) (j : ℕ) : 0 ≤ tail η j := by
  refine mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (setIntegral_nonneg measurableSet_Ioi fun Q (hQ : _ < Q) => ?_)
  exact mul_nonneg (exp_pos _).le (pow_nonneg ((div_nonneg (sq_nonneg _) hη.le).trans hQ.le) j)

private theorem tail_le_one {η : ℝ} (hη : 0 < η) (j : ℕ) : tail η j ≤ 1 := by
  rw [← sub_nonneg, one_sub_tail hη]
  refine mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (setIntegral_nonneg measurableSet_Ioc fun Q hQ => ?_)
  exact mul_nonneg (exp_pos _).le (pow_nonneg hQ.1.le j)

/-- **Markov's inequality** for `1/Q`: the errors of the small indices. -/
private theorem one_sub_tail_div_le {η : ℝ} (hη : 0 < η) (j : ℕ) :
    (1 - tail η j) / (j + 1) ≤ 5 / η := by
  set a := ((j : ℝ) + 2) ^ 2 / η with ha
  have ha0 : 0 ≤ a := div_nonneg (sq_nonneg _) hη.le
  rcases j with _ | i
  · have h : 1 - tail η 0 = 1 - exp (-a) := by
      rw [tail, ← ha]
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul]
      rw [integral_exp_neg_Ioi]
    have h2 : a = 4 / η := by
      rw [ha]
      norm_num
    rw [h, Nat.cast_zero, zero_add, div_one]
    have h3 : 4 / η ≤ 5 / η := div_le_div_of_nonneg_right (by norm_num) hη.le
    linarith [add_one_le_exp (-a)]
  · have h1 : 1 - tail η (i + 1) ≤ a / (i + 1) := by
      rw [one_sub_tail hη, ← ha]
      have hle : ∫ Q in Ioc 0 a, exp (-Q) * Q ^ (i + 1) ≤ a * i ! := by
        rw [← integral_exp_neg_mul_pow i, ← integral_const_mul]
        have h := integrableOn_exp_neg_mul_pow i
        refine (setIntegral_mono_on
          ((integrableOn_exp_neg_mul_pow (i + 1)).mono_set Ioc_subset_Ioi_self)
          ((h.mono_set Ioc_subset_Ioi_self).const_mul a) measurableSet_Ioc fun Q hQ => ?_).trans
          (setIntegral_mono_set (h.const_mul a) ?_ (Eventually.of_forall Ioc_subset_Ioi_self))
        · rw [pow_succ, ← mul_assoc, mul_comm a]
          exact mul_le_mul_of_nonneg_left hQ.2 (mul_nonneg (exp_pos _).le (pow_nonneg hQ.1.le i))
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with Q (hQ : 0 < Q)
          exact mul_nonneg ha0 (mul_nonneg (exp_pos _).le (pow_nonneg hQ.le i))
      have hi : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero i)
      refine (mul_le_mul_of_nonneg_left hle (inv_nonneg.2 (Nat.cast_nonneg _))).trans_eq ?_
      rw [Nat.factorial_succ]
      push_cast
      field_simp
    refine (div_le_div_of_nonneg_right h1 (by positivity)).trans ?_
    rw [ha, div_div, div_div, div_le_div_iff₀ (by positivity) hη]
    push_cast
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have h : ((i : ℝ) + 1 + 2) ^ 2 ≤ 5 * ((i + 1) * (i + 1 + 1)) := by nlinarith
    have := mul_le_mul_of_nonneg_right h hη.le
    linarith

/-- The distance of `tail` from the step at `j + 2 = η`. -/
private noncomputable def err (η : ℝ) (j : ℕ) : ℝ :=
  (tail η j - if (j : ℝ) + 2 ≤ η then 1 else 0) / (j + 1)

private theorem abs_err_far {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (hδη : 2 ≤ δ ^ 2 * η)
    {j : ℕ} (hj : δ * η < j + 2)
    (hfar : (j : ℝ) + 2 ≤ (1 - δ) * η ∨ (1 + δ) * η ≤ j + 2) :
    |err η j| ≤ 4 / δ ^ 2 * (1 / ((j : ℝ) + 1) ^ 2) := by
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  set N : ℝ := (j : ℝ) + 2 with hN
  have hN0 : 0 < N := by linarith
  have hδN : 2 ≤ δ * N := by
    have := mul_le_mul_of_nonneg_left hj.le hδ.le
    linarith [show δ * (δ * η) = δ ^ 2 * η by ring]
  set a := N ^ 2 / η with ha
  have ha0 : 0 ≤ a := div_nonneg (sq_nonneg _) hη.le
  have hd : 0 < δ * N / 2 := by linarith
  -- in both regions `tail - step` is the mass of a set away from the mean
  have key : |tail η j - if N ≤ η then 1 else 0| ≤ (j + 1) / (δ * N / 2) ^ 2 := by
    rcases hfar with hl | hr
    · have hle : N ≤ η := hl.trans (mul_le_of_le_one_left hη.le (by linarith))
      have haN : a ≤ (1 - δ) * N := by
        rw [ha, div_le_iff₀ hη, sq]
        have := mul_le_mul_of_nonneg_left hl hN0.le
        linarith
      rw [ite_eq_left hle, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (tail_le_one hη j)),
        one_sub_tail hη, ← hN, ← ha]
      refine integral_le_of_dist measurableSet_Ioc Ioc_subset_Ioi_self hd fun Q hQ => ?_
      refine le_trans ?_ (neg_le_abs _)
      have := hQ.2
      linarith
    · have hlt : ¬N ≤ η := by
        rw [not_le]
        exact (lt_mul_of_one_lt_left hη (by linarith)).trans_le hr
      have haN : (1 + δ) * N ≤ a := by
        rw [ha, le_div_iff₀ hη, sq]
        have := mul_le_mul_of_nonneg_left hr hN0.le
        linarith
      rw [ite_eq_right hlt, sub_zero, abs_of_nonneg (tail_nonneg hη j), tail, ← hN, ← ha]
      refine integral_le_of_dist measurableSet_Ioi (Ioi_subset_Ioi ha0) hd fun Q (hQ : a < Q) => ?_
      refine le_trans ?_ (le_abs_self _)
      linarith
  have hm : (0 : ℝ) < j + 1 := by positivity
  rw [err, ← hN, abs_div, abs_of_pos hm, div_le_iff₀ hm]
  refine key.trans ?_
  have e : 4 / δ ^ 2 * (1 / ((j : ℝ) + 1) ^ 2) * (j + 1) = 4 / (δ ^ 2 * (j + 1)) := by
    have := hδ.ne'
    have := hm.ne'
    field_simp
  rw [e, div_le_div_iff₀ (pow_pos hd 2) (mul_pos (pow_pos hδ 2) hm)]
  have h : ((j : ℝ) + 1) * (j + 1) ≤ N * N :=
    mul_le_mul (by linarith) (by linarith) hm.le hN0.le
  have := mul_le_mul_of_nonneg_left h (sq_nonneg δ)
  have e2 : 4 * (δ * N / 2) ^ 2 = δ ^ 2 * (N * N) := by ring
  rw [e2]
  linarith

private theorem abs_err_near {η : ℝ} (hη : 0 < η) (j : ℕ) : |err η j| ≤ 1 / ((j : ℝ) + 1) := by
  have hm : (0 : ℝ) < j + 1 := by positivity
  rw [err, abs_div, abs_of_pos hm]
  refine div_le_div_of_nonneg_right ?_ hm.le
  have h0 := tail_nonneg hη j
  have h1 := tail_le_one hη j
  split_ifs <;> exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem summable_inv_sq_succ : Summable fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2 := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  exact h.congr fun j => by rw [Nat.cast_add_one]

/-- The sum of the errors, for `η` large compared with `1/δ`. -/
private theorem summable_err_and_le {η δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 2)
    (hδη : 2 ≤ δ ^ 2 * η) (h4 : 4 ≤ η) :
    Summable (err η) ∧ ‖∑' j, err η j‖
      ≤ 13 * δ + 8 / η
        + 4 / δ ^ 2 * ∑' i : ℕ, 1 / (((i + (⌊δ * η⌋₊ - 1) : ℕ) : ℝ) + 1) ^ 2 := by
  have hη : 0 < η := lt_of_lt_of_le four_pos h4
  set J := ⌊δ * η⌋₊ - 1 with hJ
  set lo := ⌊(1 - δ) * η⌋₊ - 1 with hlo
  set hi := ⌊(1 + δ) * η⌋₊ with hhi
  have hδ4 : 2 ≤ δ * η := by
    have h := mul_le_mul_of_nonneg_right (show δ ^ 2 ≤ δ by nlinarith) hη.le
    linarith
  -- the three majorants
  set u : ℕ → ℝ := fun j => if j ∈ Finset.range ⌊δ * η⌋₊ then 5 / η else 0 with hu
  set w : ℕ → ℝ := fun j => if j ∈ Finset.Ico lo hi then 4 / η else 0 with hw
  set t : ℕ → ℝ := fun j => if J ≤ j then 4 / δ ^ 2 * (1 / ((j : ℝ) + 1) ^ 2) else 0 with ht
  have hu_s : Summable u := summable_of_ne_finset_zero (s := Finset.range ⌊δ * η⌋₊)
    fun j hj => by simp only [hu, ite_eq_right hj]
  have hw_s : Summable w := summable_of_ne_finset_zero (s := Finset.Ico lo hi)
    fun j hj => by simp only [hw, ite_eq_right hj]
  have hq : ∀ j : ℕ, 0 ≤ 4 / δ ^ 2 * (1 / ((j : ℝ) + 1) ^ 2) := fun j => by positivity
  have ht_s : Summable t := by
    refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_)
      (summable_inv_sq_succ.mul_left (4 / δ ^ 2))
    · simp only [ht]
      split_ifs
      exacts [hq j, le_rfl]
    · simp only [ht]
      split_ifs
      exacts [le_rfl, hq j]
  have hu0 : ∀ j, 0 ≤ u j := fun j => by
    simp only [hu]
    split_ifs <;> positivity
  have hw0 : ∀ j, 0 ≤ w j := fun j => by
    simp only [hw]
    split_ifs <;> positivity
  have ht0 : ∀ j, 0 ≤ t j := fun j => by
    simp only [ht]
    split_ifs
    exacts [hq j, le_rfl]
  -- every error is below the sum of the majorants
  have hle : ∀ j, ‖err η j‖ ≤ u j + w j + t j := by
    intro j
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hm : (0 : ℝ) < j + 1 := by positivity
    rw [norm_eq_abs]
    rcases le_or_gt ((j : ℝ) + 2) (δ * η) with hs | hs
    · have hle : (j : ℝ) + 2 ≤ η := hs.trans (mul_le_of_le_one_left hη.le (by linarith))
      have hmem : j ∈ Finset.range ⌊δ * η⌋₊ := by
        rw [Finset.mem_range]
        refine Nat.lt_of_succ_le (Nat.le_floor ?_)
        push_cast
        linarith
      have h : |err η j| ≤ 5 / η := by
        rw [err, ite_eq_left hle, abs_div, abs_of_pos hm, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.2 (tail_le_one hη j))]
        exact one_sub_tail_div_le hη j
      have e : u j = 5 / η := by simp only [hu, ite_eq_left hmem]
      linarith [hw0 j, ht0 j]
    have hJj : J ≤ j := by
      have h1 : ⌊δ * η⌋₊ < j + 2 := (Nat.floor_lt (by positivity)).2 (by exact_mod_cast hs)
      omega
    have et : t j = 4 / δ ^ 2 * (1 / ((j : ℝ) + 1) ^ 2) := by simp only [ht, ite_eq_left hJj]
    by_cases hfar : (j : ℝ) + 2 ≤ (1 - δ) * η ∨ (1 + δ) * η ≤ j + 2
    · have h := abs_err_far hη hδ hδη hs hfar
      linarith [hu0 j, hw0 j]
    · rw [not_or, not_le, not_le] at hfar
      have hmem : j ∈ Finset.Ico lo hi := by
        rw [Finset.mem_Ico]
        constructor
        · have h1 : ⌊(1 - δ) * η⌋₊ < j + 2 :=
            (Nat.floor_lt (mul_nonneg (by linarith) hη.le)).2 (by exact_mod_cast hfar.1)
          omega
        · have h1 : j + 2 ≤ ⌊(1 + δ) * η⌋₊ := Nat.le_floor (by
            push_cast
            linarith)
          omega
      have h : |err η j| ≤ 4 / η := by
        refine (abs_err_near hη j).trans ?_
        rw [div_le_div_iff₀ hm hη]
        have := mul_le_mul_of_nonneg_right hδ1.le hη.le
        linarith [hfar.1]
      have e : w j = 4 / η := by simp only [hw, ite_eq_left hmem]
      linarith [hu0 j, ht0 j]
  have hsum := (hu_s.add hw_s).add ht_s
  refine ⟨Summable.of_norm_bounded hsum hle, ?_⟩
  refine (tsum_of_norm_bounded hsum.hasSum hle).trans ?_
  rw [(hu_s.add hw_s).tsum_add ht_s, hu_s.tsum_add hw_s]
  have h1 : ∑' j, u j ≤ 5 * δ := by
    rw [tsum_eq_sum (s := Finset.range ⌊δ * η⌋₊) fun j hj => by simp only [hu, ite_eq_right hj]]
    simp only [hu, Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    have h := Nat.floor_le (show 0 ≤ δ * η by positivity)
    have := mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ 5 / η by positivity)
    refine this.trans_eq ?_
    field_simp
  have h2 : ∑' j, w j ≤ 8 * δ + 8 / η := by
    rw [tsum_eq_sum (s := Finset.Ico lo hi) fun j hj => by simp only [hw, ite_eq_right hj]]
    simp only [hw, Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, Nat.card_Ico,
      nsmul_eq_mul]
    have hcard : ((hi - lo : ℕ) : ℝ) ≤ 2 * δ * η + 2 := by
      have h3 := Nat.floor_le (show 0 ≤ (1 + δ) * η by positivity)
      have h4' := Nat.lt_floor_add_one ((1 - δ) * η)
      have h5 : 1 ≤ ⌊(1 - δ) * η⌋₊ := Nat.le_floor (by
        have := mul_le_mul_of_nonneg_right hδ1.le hη.le
        push_cast
        linarith)
      have h6 : ⌊(1 - δ) * η⌋₊ ≤ ⌊(1 + δ) * η⌋₊ :=
        Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith) hη.le)
      have h7 : lo ≤ hi := by omega
      have h8 : (lo : ℝ) = (⌊(1 - δ) * η⌋₊ : ℝ) - 1 := by
        rw [hlo, Nat.cast_sub h5, Nat.cast_one]
      rw [Nat.cast_sub h7, h8]
      have : (hi : ℝ) ≤ (1 + δ) * η := h3
      linarith
    have := mul_le_mul_of_nonneg_right hcard (show (0 : ℝ) ≤ 4 / η by positivity)
    refine this.trans_eq ?_
    field_simp
    ring
  have h3 : ∑' j, t j = 4 / δ ^ 2 * ∑' i : ℕ, 1 / (((i + J : ℕ) : ℝ) + 1) ^ 2 := by
    have h := ht_s.sum_add_tsum_nat_add J
    have h0 : ∑ j ∈ Finset.range J, t j = 0 := Finset.sum_eq_zero fun j hj => by
      rw [Finset.mem_range] at hj
      simp only [ht, ite_eq_right (not_le.2 hj)]
    rw [h0, zero_add] at h
    rw [← h, ← tsum_mul_left]
    refine tsum_congr fun i => ?_
    simp only [ht, ite_eq_left (Nat.le_add_left J i)]
  linarith

private theorem tendsto_tsum_err : Tendsto (fun η => ∑' j, err η j) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := min (ε / 26) (1 / 4) with hδd
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hJ : Tendsto (fun η : ℝ => ⌊δ * η⌋₊ - 1) atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp
      (tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop hδ))
  have htail := ((tendsto_sum_nat_add fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2).comp hJ).const_mul
    (4 / δ ^ 2)
  rw [mul_zero] at htail
  have h4 : Tendsto (fun η : ℝ => 8 / η) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [htail.eventually_lt_const (show 0 < ε / 4 by positivity),
    h4.eventually_lt_const (show 0 < ε / 4 by positivity),
    eventually_ge_atTop 4, (tendsto_id.const_mul_atTop (pow_pos hδ 2)).eventually_ge_atTop 2]
    with η h1 h2 h3 h5
  rw [id_eq] at h5
  rw [dist_zero_right]
  have h := (summable_err_and_le hδ hδ1 h5 h3).2
  have hε13 : 13 * δ ≤ ε / 2 := by
    have := min_le_left (ε / 26) (1 / 4)
    rw [← hδd] at this
    linarith
  rw [Function.comp_apply] at h1
  linarith

private theorem tendsto_harmonic_floor_sub_log :
    Tendsto (fun η : ℝ => (harmonic (⌊η⌋₊ - 1) : ℝ) - log η) atTop
      (𝓝 eulerMascheroniConstant) := by
  have hN : Tendsto (fun η : ℝ => ⌊η⌋₊ - 1) atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp tendsto_nat_floor_atTop
  have h1 := tendsto_harmonic_sub_log.comp hN
  have h2 : Tendsto (fun η : ℝ => (((⌊η⌋₊ - 1 : ℕ)) : ℝ) / η) atTop (𝓝 1) := by
    have h := (tendsto_nat_floor_div_atTop (R := ℝ)).sub
      (tendsto_const_nhds.div_atTop (tendsto_id (α := ℝ) (x := atTop)) (a := (1 : ℝ)))
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with η hη
    have h1 : 1 ≤ ⌊η⌋₊ := Nat.le_floor (by exact_mod_cast hη)
    rw [Nat.cast_sub h1, Nat.cast_one, id_eq, sub_div]
  have h3 := h1.add (h2.log one_ne_zero)
  rw [log_one, add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with η hη
  have h4 : 2 ≤ ⌊η⌋₊ := Nat.le_floor (by exact_mod_cast hη)
  have h5 : ((⌊η⌋₊ - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [Function.comp_apply]
  rw [log_div h5 (by positivity)]
  ring

/-- The sum of the steps is a harmonic number. -/
private theorem hasSum_step {η : ℝ} (hη : 1 ≤ η) :
    HasSum (fun j : ℕ => (if (j : ℝ) + 2 ≤ η then 1 else 0) / ((j : ℝ) + 1))
      (harmonic (⌊η⌋₊ - 1)) := by
  have hiff : ∀ j : ℕ, (j : ℝ) + 2 ≤ η ↔ j < ⌊η⌋₊ - 1 := by
    intro j
    have h : j + 2 ≤ ⌊η⌋₊ ↔ ((j + 2 : ℕ) : ℝ) ≤ η := Nat.le_floor_iff (zero_le_one.trans hη)
    rw [Nat.cast_add, Nat.cast_ofNat] at h
    rw [← h]
    omega
  have e : (harmonic (⌊η⌋₊ - 1) : ℝ) = ∑ j ∈ Finset.range (⌊η⌋₊ - 1),
      (if (j : ℝ) + 2 ≤ η then 1 else 0) / ((j : ℝ) + 1) := by
    rw [harmonic]
    push_cast
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ite_eq_left ((hiff j).2 (Finset.mem_range.1 hj)), one_div]
  rw [e]
  refine hasSum_sum_of_ne_finset_zero fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [ite_eq_right (mt (hiff j).1 hj), zero_div]

private theorem hasSum_succ {η : ℝ} (h1 : 1 ≤ η) (herr : Summable (err η)) :
    HasSum (fun j => gammaThreshold η (j + 1))
      ((∑' j, err η j) + harmonic (⌊η⌋₊ - 1)) := by
  refine (herr.hasSum.add (hasSum_step h1)).congr_fun fun j => ?_
  rw [gammaThreshold_succ, err]
  ring

theorem summable_gammaThreshold {η : ℝ} (hη : 0 < η) : Summable (gammaThreshold η) := by
  refine (summable_nat_add_iff 1).1 ?_
  simp only [gammaThreshold_succ]
  -- Chebyshev beyond `2η`
  refine Summable.of_norm_bounded_eventually_nat (summable_inv_sq_succ.mul_left (4 * η ^ 2)) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * η)] with j hj
  have hm : (0 : ℝ) < j + 1 := by positivity
  set a := ((j : ℝ) + 2) ^ 2 / η with ha
  have had : (j + 1 : ℝ) ^ 2 / (2 * η) ≤ a - (j + 1) := by
    have e : a - (j + 1) - (j + 1 : ℝ) ^ 2 / (2 * η)
        = ((j + 1) * (j + 1 - 2 * η) + 4 * j + 6) / (2 * η) := by
      rw [ha]
      have := hη.ne'
      field_simp
      ring
    have h : 0 ≤ a - (j + 1) - (j + 1 : ℝ) ^ 2 / (2 * η) := by
      rw [e]
      refine div_nonneg ?_ (by positivity)
      have := mul_nonneg hm.le (show (0 : ℝ) ≤ j + 1 - 2 * η by linarith)
      linarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg j]
    linarith
  have hd : 0 < (j + 1 : ℝ) ^ 2 / (2 * η) := by positivity
  have hb : tail η j ≤ (j + 1) / ((j + 1 : ℝ) ^ 2 / (2 * η)) ^ 2 := by
    rw [tail, ← ha]
    refine integral_le_of_dist measurableSet_Ioi
      (Ioi_subset_Ioi (div_nonneg (sq_nonneg _) hη.le)) hd fun Q (hQ : a < Q) => ?_
    refine le_trans ?_ (le_abs_self _)
    linarith
  rw [norm_of_nonneg (div_nonneg (tail_nonneg hη j) hm.le), div_le_iff₀ hm]
  refine hb.trans ?_
  have e1 : (j + 1 : ℝ) / ((j + 1) ^ 2 / (2 * η)) ^ 2 = 4 * η ^ 2 / (j + 1) ^ 3 := by
    have := hm.ne'
    have := hη.ne'
    field_simp
    ring
  have e2 : 4 * η ^ 2 * (1 / (j + 1 : ℝ) ^ 2) * (j + 1) = 4 * η ^ 2 / (j + 1) := by
    have := hm.ne'
    field_simp
  rw [e1, e2]
  refine div_le_div_of_nonneg_left (by positivity) hm ?_
  exact le_self_pow₀ (by linarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg j]) three_ne_zero

/-- **The sum of the tails**: `∑ T_k(η) - 2 log η → 0` for `η → ∞`. -/
theorem tendsto_tsum_gammaThreshold_sub_two_log :
    Tendsto (fun η => (∑' k, gammaThreshold η k) - 2 * log η) atTop (𝓝 0) := by
  have h0 : Tendsto (fun η : ℝ => gammaThreshold η 0 - log η) atTop
      (𝓝 (-eulerMascheroniConstant)) := by
    have hinv : Tendsto (fun η : ℝ => η⁻¹) atTop (𝓝[>] 0) := tendsto_inv_atTop_nhdsGT_zero
    refine (tendsto_integral_exp_neg_div_add_log.comp hinv).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with η hη
    rw [Function.comp_apply, log_inv, ← sub_eq_add_neg, gammaThreshold]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, Nat.cast_zero, zero_add,
      one_pow, zero_sub, zpow_neg_one, div_eq_mul_inv]
  have h := (h0.add tendsto_tsum_err).add tendsto_harmonic_floor_sub_log
  rw [add_zero, neg_add_cancel] at h
  refine h.congr' ?_
  -- for large `η` the series is split
  filter_upwards [eventually_ge_atTop (32 : ℝ)] with η hη
  have herr : Summable (err η) :=
    (summable_err_and_le (δ := 1 / 4) (by norm_num) (by norm_num) (by linarith) (by linarith)).1
  rw [(summable_gammaThreshold (by linarith)).tsum_eq_zero_add,
    (hasSum_succ (by linarith) herr).tsum_eq]
  ring

end PhysicsMath.Mathematics
