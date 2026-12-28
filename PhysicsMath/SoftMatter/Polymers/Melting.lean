module

public import PhysicsMath.Mathematics.PowerSeriesAtOne
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Subadditive

/-!
# Melting of DNA: the model of Poland and Scheraga

The two strands of a double helix are bound in some places and form loops in others. A
configuration of `N` base pairs that starts and ends with a bound pair is a sequence of loops; a
loop from one bound pair to the next, `n` steps later, has the weight `q n` (`q 1` for two
neighbouring bound pairs), and every bound pair gains the factor `w = e^{binding energy/T}`. Hence
`Z_0 = 1`, `Z_N = ∑_{n=1}^N w q(n) Z_{N-n}`.

With `φ(x) = ∑ q(n) x^n` and `w_c = 1/φ(1)` (zero if the sum diverges): the free energy per pair
`G = lim (log Z_N)/N` vanishes for `w ≤ w_c`, and for `w > w_c` it is the positive solution of
`w φ(e^{-G}) = 1`.

## Physical assumptions
- The model is an **input**: independent loops with the weights `q n`, from which the free energy of
  the separated strands has been subtracted. The partition function is defined by the recursion
  above; the loop weights are not derived from a statistics of polymers. For loops of an ideal or
  self-avoiding polymer `q n ≈ σ n^{-c}`.

## Main definitions
- `IsLoopWeight`: `q n ≥ 0`, `q 1 > 0`, `q n > 0` for large `n` and `log (q n)/n → 0`
- `dnaPartition`: `Z_N`
- `loopSum`: `φ`, `criticalWeight`: `w_c`, `dnaFreeEnergy`: `G`

## Main results
- `tendsto_log_dnaPartition_div`: the limit `G` exists
- `dnaFreeEnergy_eq_zero`: `G = 0` for `w ≤ w_c`
- `dnaFreeEnergy_spec`, `dnaFreeEnergy_eq_of_loopSum`: for `w > w_c`, `G > 0` is the solution of
  `w φ(e^{-G}) = 1`

The fraction of bound pairs and the order of the transition are in `MeltingOrder.lean`.

## Not covered
Sequence disorder, the value of the loop exponent (with excluded volume between a loop and the rest
of the chain it is larger than two: Kafri, Mukamel and Peliti), unbound ends, and dynamics.

## References
- D. Poland, H. A. Scheraga, *Phase transitions in one dimension and the helix–coil transition in
  polyamino acids*, J. Chem. Phys. **45**, 1456 (1966)
- M. E. Fisher, *Effect of excluded volume on phase transitions in biopolymers*, J. Chem. Phys.
  **45**, 1469 (1966)
- Y. Kafri, D. Mukamel, L. Peliti, *Why is the DNA denaturation transition first order?*, Phys.
  Rev. Lett. **85**, 4988 (2000)
-/

@[expose] public section

open Real Filter Set Finset PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.SoftMatter.Polymers

/-- Admissible weights of the loops: nonnegative, two neighbouring pairs can be bound, long loops
are possible and their weight is not exponential in the length. -/
structure IsLoopWeight (q : ℕ → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ q n
  one_pos : 0 < q 1
  eventually_pos : ∀ᶠ n in atTop, 0 < q n
  tendsto_log_div : Tendsto (fun n : ℕ => log (q n) / n) atTop (𝓝 0)

/-- The partition function of `N` steps that start and end with a bound pair:
`Z_0 = 1`, `Z_N = ∑_{n=1}^{N} w q(n) Z_{N-n}`. -/
noncomputable def dnaPartition (w : ℝ) (q : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | N + 1 => ∑ k : Fin (N + 1), w * q (k + 1) * dnaPartition w q (N - k)
decreasing_by exact Nat.lt_succ_of_le (Nat.sub_le _ _)

/-- `φ(x) = ∑_{n ≥ 1} q(n) x^n`. -/
noncomputable def loopSum (q : ℕ → ℝ) (x : ℝ) : ℝ := ∑' n, q (n + 1) * x ^ (n + 1)

/-- The critical weight `w_c = 1/φ(1)` of a bound pair. It is zero if `φ(1)` diverges, as in the
convention for `∑'` and the inverse in Lean. -/
noncomputable def criticalWeight (q : ℕ → ℝ) : ℝ := (∑' n, q (n + 1))⁻¹

/-- The free energy per base pair, divided by `-T`: the limit of `(log Z_N)/N`. -/
noncomputable def dnaFreeEnergy (q : ℕ → ℝ) (w : ℝ) : ℝ :=
  limUnder atTop fun N : ℕ => log (dnaPartition w q N) / N

variable {q : ℕ → ℝ} {w x : ℝ}

theorem dnaPartition_zero (w : ℝ) (q : ℕ → ℝ) : dnaPartition w q 0 = 1 := by
  rw [dnaPartition]

theorem dnaPartition_succ (w : ℝ) (q : ℕ → ℝ) (N : ℕ) :
    dnaPartition w q (N + 1)
      = ∑ k ∈ range (N + 1), w * q (k + 1) * dnaPartition w q (N - k) := by
  rw [dnaPartition, Fin.sum_univ_eq_sum_range fun k => w * q (k + 1) * dnaPartition w q (N - k)]

theorem dnaPartition_nonneg (hq : IsLoopWeight q) (hw : 0 ≤ w) (N : ℕ) :
    0 ≤ dnaPartition w q N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    cases N with
    | zero => rw [dnaPartition_zero]; exact zero_le_one
    | succ N =>
      rw [dnaPartition_succ]
      exact sum_nonneg fun k _ => mul_nonneg (mul_nonneg hw (hq.nonneg _)) (ih _ (by lia))

/-- Configurations with a bound pair at a given place: `Z_N Z_M ≤ Z_{N+M}`. -/
theorem mul_le_dnaPartition_add (hq : IsLoopWeight q) (hw : 0 ≤ w) (N M : ℕ) :
    dnaPartition w q N * dnaPartition w q M ≤ dnaPartition w q (N + M) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    cases N with
    | zero => rw [dnaPartition_zero, one_mul, Nat.zero_add]
    | succ N =>
      rw [Nat.add_right_comm, dnaPartition_succ, dnaPartition_succ, sum_mul]
      refine (sum_le_sum fun k hk => ?_).trans (sum_le_sum_of_subset_of_nonneg
        (range_subset_range.2 (by lia : N + 1 ≤ N + M + 1)) fun k _ _ => ?_)
      · rw [Finset.mem_range] at hk
        rw [mul_assoc, show N + M - k = N - k + M by lia]
        exact mul_le_mul_of_nonneg_left (ih _ (by lia)) (mul_nonneg hw (hq.nonneg _))
      · exact mul_nonneg (mul_nonneg hw (hq.nonneg _)) (dnaPartition_nonneg hq hw _)

theorem dnaPartition_pos (hq : IsLoopWeight q) (hw : 0 < w) (N : ℕ) : 0 < dnaPartition w q N := by
  have h1 : 0 < dnaPartition w q 1 := by
    rw [dnaPartition_succ, sum_range_one, Nat.sub_self, dnaPartition_zero, mul_one]
    exact mul_pos hw hq.one_pos
  induction N with
  | zero => rw [dnaPartition_zero]; exact one_pos
  | succ N ih => exact (mul_pos ih h1).trans_le (mul_le_dnaPartition_add hq hw.le N 1)

/-! ### The generating function of the loops -/

/-- `∑ q(n) x^n` converges for `0 ≤ x < 1`. -/
theorem summable_loop (hq : IsLoopWeight q) (h0 : 0 ≤ x) (h1 : x < 1) :
    Summable fun n => q n * x ^ n := by
  obtain ⟨c, hxc, hc1⟩ := exists_between h1
  have hc0 : 0 < c := h0.trans_lt hxc
  -- `q n ≤ (c/x)^n` for large `n`, stated with `y = (x + c)/2`
  obtain ⟨y, hxy, hyc⟩ := exists_between hxc
  have hy0 : 0 < y := h0.trans_lt hxy
  have hlog : 0 < log (c / y) := log_pos ((one_lt_div hy0).2 hyc)
  refine Summable.of_norm_bounded_eventually_nat (summable_geometric_of_lt_one hc0.le hc1) ?_
  filter_upwards [hq.tendsto_log_div.eventually_le_const hlog, hq.eventually_pos,
    eventually_gt_atTop 0] with n hn hpos hn0
  rw [div_le_iff₀ (Nat.cast_pos.2 hn0), mul_comm, ← log_pow, log_le_log_iff hpos
    (pow_pos (div_pos hc0 hy0) n)] at hn
  rw [Real.norm_of_nonneg (mul_nonneg (hq.nonneg n) (pow_nonneg h0 n))]
  calc q n * x ^ n ≤ (c / y) ^ n * y ^ n :=
        mul_le_mul hn (pow_le_pow_left₀ h0 hxy.le n) (pow_nonneg h0 n)
          (pow_nonneg (div_pos hc0 hy0).le n)
    _ = c ^ n := by rw [← mul_pow, div_mul_cancel₀ c hy0.ne']

/-- The series of `φ` converges for `0 ≤ x < 1`. -/
theorem summable_loopSum (hq : IsLoopWeight q) (h0 : 0 ≤ x) (h1 : x < 1) :
    Summable fun n => q (n + 1) * x ^ (n + 1) :=
  (summable_nat_add_iff 1).2 (summable_loop hq h0 h1)

/-- `φ(x) = x ∑ q(n+1) x^n`. -/
theorem loopSum_eq_mul (q : ℕ → ℝ) (x : ℝ) :
    loopSum q x = x * ∑' n, q (n + 1) * x ^ n := by
  rw [loopSum, ← tsum_mul_left]
  exact tsum_congr fun n => by rw [pow_succ]; ring

/-- `∑ q(n+1) x^n` converges for `0 ≤ x < 1`. -/
theorem summable_shift (hq : IsLoopWeight q) :
    ∀ y : ℝ, 0 ≤ y → y < 1 → Summable fun n => q (n + 1) * y ^ n := by
  intro y h0 h1
  rcases h0.eq_or_lt with rfl | hy
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    rw [zero_pow (by simpa using hn), mul_zero]
  refine ((summable_loopSum hq h0 h1).div_const y).congr fun n => ?_
  rw [pow_succ]
  field_simp

theorem loopSum_nonneg (hq : IsLoopWeight q) (h0 : 0 ≤ x) : 0 ≤ loopSum q x :=
  tsum_nonneg fun _ => mul_nonneg (hq.nonneg _) (pow_nonneg h0 _)

/-- `φ` increases strictly on `[0, 1)`. -/
theorem strictMonoOn_loopSum (hq : IsLoopWeight q) : StrictMonoOn (loopSum q) (Ico 0 1) := by
  intro a ha b hb hab
  refine Summable.tsum_lt_tsum (i := 0) (fun n => ?_) ?_ (summable_loopSum hq ha.1 ha.2)
    (summable_loopSum hq hb.1 hb.2)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.1 hab.le _) (hq.nonneg _)
  · simpa using mul_lt_mul_of_pos_left hab hq.one_pos

private theorem continuousOn_loopSum (hq : IsLoopWeight q) {b : ℝ} (h0 : 0 ≤ b) (h1 : b < 1) :
    ContinuousOn (loopSum q) (Icc 0 b) := by
  have h := continuousOn_powerSeries (a := fun n => q (n + 1)) (fun n => hq.nonneg _)
    (summable_shift hq b h0 h1)
  refine (continuousOn_id.mul h).congr fun y _ => ?_
  exact loopSum_eq_mul q y

/-! ### The free energy -/

/-- `Z_N x^N ≤ 1` if `w φ(x) ≤ 1`. -/
private theorem dnaPartition_mul_pow_le_one (hq : IsLoopWeight q) (hw : 0 ≤ w) (h0 : 0 ≤ x)
    (hs : Summable fun n => q (n + 1) * x ^ (n + 1)) (h : w * loopSum q x ≤ 1) (N : ℕ) :
    dnaPartition w q N * x ^ N ≤ 1 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    cases N with
    | zero => rw [dnaPartition_zero, pow_zero, one_mul]
    | succ N =>
      have h1 : dnaPartition w q (N + 1) * x ^ (N + 1)
          ≤ ∑ k ∈ range (N + 1), w * (q (k + 1) * x ^ (k + 1)) := by
        rw [dnaPartition_succ, sum_mul]
        refine sum_le_sum fun k hk => ?_
        rw [Finset.mem_range] at hk
        have h2 : x ^ (N + 1) = x ^ (k + 1) * x ^ (N - k) := by
          rw [← pow_add]; congr 1; lia
        calc w * q (k + 1) * dnaPartition w q (N - k) * x ^ (N + 1)
            = w * (q (k + 1) * x ^ (k + 1)) * (dnaPartition w q (N - k) * x ^ (N - k)) := by
              rw [h2]; ring
          _ ≤ w * (q (k + 1) * x ^ (k + 1)) * 1 :=
              mul_le_mul_of_nonneg_left (ih _ (by lia))
                (mul_nonneg hw (mul_nonneg (hq.nonneg _) (pow_nonneg h0 _)))
          _ = w * (q (k + 1) * x ^ (k + 1)) := mul_one _
      rw [← mul_sum] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left (hs.sum_le_tsum _
        fun n _ => mul_nonneg (hq.nonneg _) (pow_nonneg h0 _)) hw).trans h)

private theorem exists_small (hq : IsLoopWeight q) (w : ℝ) :
    ∃ x, 0 < x ∧ x < 1 ∧ w * loopSum q x < 1 := by
  have h := (continuousOn_loopSum hq (b := 1 / 2) (by norm_num) (by norm_num)) 0
    ⟨le_rfl, by norm_num⟩
  have h0 : loopSum q 0 = 0 := by simp [loopSum]
  have h1 := (h.tendsto.const_mul w)
  rw [h0, mul_zero] at h1
  have h2 : Tendsto (fun y => w * loopSum q y) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    h1.mono_left (nhdsWithin_le_iff.2 (mem_of_superset
      (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)) Ioo_subset_Icc_self))
  obtain ⟨y, hy, hy01⟩ := ((h2.eventually_lt_const one_pos).and
    (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  exact ⟨y, hy01.1, hy01.2, hy⟩

private theorem log_le_of_mul_pow_le_one (hq : IsLoopWeight q) (hw : 0 < w) (h0 : 0 < x) {N : ℕ}
    (h : dnaPartition w q N * x ^ N ≤ 1) : log (dnaPartition w q N) ≤ N * -log x := by
  have h1 := log_le_log (mul_pos (dnaPartition_pos hq hw N) (pow_pos h0 N)) h
  rw [log_mul (dnaPartition_pos hq hw N).ne' (pow_pos h0 N).ne', log_pow, log_one] at h1
  linarith

/-- **The free energy exists**: `(log Z_N)/N` converges, to the supremum of its values. -/
private theorem tendsto_and_le (hq : IsLoopWeight q) (hw : 0 < w) :
    Tendsto (fun N : ℕ => log (dnaPartition w q N) / N) atTop (𝓝 (dnaFreeEnergy q w))
      ∧ ∀ N : ℕ, log (dnaPartition w q N) ≤ N * dnaFreeEnergy q w := by
  set u : ℕ → ℝ := fun N => -log (dnaPartition w q N) with hu
  have hsub : Subadditive u := by
    intro N M
    have h := log_le_log (mul_pos (dnaPartition_pos hq hw N) (dnaPartition_pos hq hw M))
      (mul_le_dnaPartition_add hq hw.le N M)
    rw [log_mul (dnaPartition_pos hq hw N).ne' (dnaPartition_pos hq hw M).ne'] at h
    simp only [u]
    linarith
  have hbdd : BddBelow (range fun n => u n / n) := by
    obtain ⟨y, hy0, hy1, hy⟩ := exists_small hq w
    refine ⟨log y, ?_⟩
    rintro _ ⟨N, rfl⟩
    have h := log_le_of_mul_pow_le_one hq hw hy0 (dnaPartition_mul_pow_le_one hq hw.le hy0.le
      (summable_loopSum hq hy0.le hy1) hy.le N)
    rcases N.eq_zero_or_pos with rfl | hN
    · simp only [Nat.cast_zero, div_zero]
      exact log_nonpos hy0.le hy1.le
    rw [le_div_iff₀ (Nat.cast_pos.2 hN)]
    simp only [u]
    linarith
  have h := (hsub.tendsto_lim hbdd).neg
  have heq : (fun N => -(u N / N)) = fun N : ℕ => log (dnaPartition w q N) / N := by
    funext N
    simp only [u, neg_div, neg_neg]
  rw [heq] at h
  have hG : dnaFreeEnergy q w = -hsub.lim := h.limUnder_eq
  refine ⟨hG ▸ h, fun N => ?_⟩
  rcases N.eq_zero_or_pos with rfl | hN
  · simp [dnaPartition_zero]
  have h1 := hsub.lim_le_div hbdd hN.ne'
  rw [le_div_iff₀ (Nat.cast_pos.2 hN)] at h1
  rw [hG]
  simp only [u] at h1
  linarith

/-- `(log Z_N)/N → G(w)`. -/
theorem tendsto_log_dnaPartition_div (hq : IsLoopWeight q) (hw : 0 < w) :
    Tendsto (fun N : ℕ => log (dnaPartition w q N) / N) atTop (𝓝 (dnaFreeEnergy q w)) :=
  (tendsto_and_le hq hw).1

private theorem dnaFreeEnergy_le (hq : IsLoopWeight q) (hw : 0 < w) (h0 : 0 < x)
    (hs : Summable fun n => q (n + 1) * x ^ (n + 1)) (h : w * loopSum q x ≤ 1) :
    dnaFreeEnergy q w ≤ -log x := by
  refine le_of_tendsto (tendsto_log_dnaPartition_div hq hw) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [div_le_iff₀ (Nat.cast_pos.2 hN), mul_comm]
  exact log_le_of_mul_pow_le_one hq hw h0
    (dnaPartition_mul_pow_le_one hq hw.le h0.le hs h N)

/-- The free energy is not negative: already one loop from end to end costs no exponential. -/
theorem dnaFreeEnergy_nonneg (hq : IsLoopWeight q) (hw : 0 < w) : 0 ≤ dnaFreeEnergy q w := by
  have hlim : Tendsto (fun N : ℕ => log w / N + log (q N) / N) atTop (𝓝 (0 + 0)) :=
    (tendsto_const_div_atTop_nhds_zero_nat (log w)).add hq.tendsto_log_div
  rw [add_zero] at hlim
  refine le_of_tendsto_of_tendsto hlim (tendsto_log_dnaPartition_div hq hw) ?_
  filter_upwards [hq.eventually_pos, eventually_gt_atTop 0] with N hN hN0
  rw [← add_div, ← log_mul hw.ne' hN.ne']
  refine div_le_div_of_nonneg_right (log_le_log (mul_pos hw hN) ?_) (Nat.cast_nonneg N)
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_lt hN0
  rw [Nat.zero_add, dnaPartition_succ]
  refine le_trans (le_of_eq ?_) (single_le_sum (fun k _ => mul_nonneg (mul_nonneg hw.le
    (hq.nonneg _)) (dnaPartition_nonneg hq hw.le _)) (self_mem_range_succ M))
  rw [Nat.sub_self, dnaPartition_zero, mul_one]

/-- `φ(1) > 0` if it converges. -/
theorem tsum_shift_pos (hq : IsLoopWeight q) (hs : Summable fun n => q (n + 1)) :
    0 < ∑' n, q (n + 1) :=
  hs.tsum_pos (fun _ => hq.nonneg _) 0 hq.one_pos

/-- `w ≤ w_c` means that `φ(1)` converges and `w φ(1) ≤ 1`. -/
private theorem le_criticalWeight_iff (hq : IsLoopWeight q) (hw : 0 < w) :
    w ≤ criticalWeight q ↔ (Summable fun n => q (n + 1)) ∧ w * loopSum q 1 ≤ 1 := by
  have h1 : loopSum q 1 = ∑' n, q (n + 1) := by simp [loopSum]
  rw [h1, criticalWeight]
  by_cases hs : Summable fun n => q (n + 1)
  · rw [le_inv_comm₀ hw (tsum_shift_pos hq hs), ← one_div, le_div_iff₀ hw, mul_comm]
    exact ⟨fun h => ⟨hs, h⟩, fun h => h.2⟩
  · rw [tsum_eq_zero_of_not_summable hs, inv_zero]
    exact ⟨fun h => absurd h hw.not_ge, fun h => absurd h.1 hs⟩

/-- **No bound phase below the critical weight**: `G = 0` for `w ≤ w_c`. -/
theorem dnaFreeEnergy_eq_zero (hq : IsLoopWeight q) (hw : 0 < w) (h : w ≤ criticalWeight q) :
    dnaFreeEnergy q w = 0 := by
  obtain ⟨hs, h1⟩ := (le_criticalWeight_iff hq hw).1 h
  refine le_antisymm ?_ (dnaFreeEnergy_nonneg hq hw)
  have := dnaFreeEnergy_le hq hw one_pos (by simpa using hs) h1
  rwa [log_one, neg_zero] at this

/-- **The renewal argument**: if `w φ(x) = 1` with `0 < x < 1`, then `G = -log x`. -/
private theorem dnaFreeEnergy_eq_neg_log (hq : IsLoopWeight q) (hw : 0 < w) (h0 : 0 < x)
    (h1 : x < 1) (h : w * loopSum q x = 1) : dnaFreeEnergy q w = -log x := by
  have hs := summable_loopSum hq h0.le h1
  refine le_antisymm (dnaFreeEnergy_le hq hw h0 hs h.le) (not_lt.1 fun hlt => ?_)
  -- otherwise `∑ Z_N x^N` converges
  set u : ℕ → ℝ := fun N => dnaPartition w q N * x ^ N with hu
  set p : ℕ → ℝ := fun k => w * (q (k + 1) * x ^ (k + 1)) with hp
  have hu0 : ∀ N, 0 ≤ u N := fun N =>
    mul_nonneg (dnaPartition_nonneg hq hw.le N) (pow_nonneg h0.le N)
  have hp0 : ∀ k, 0 ≤ p k := fun k =>
    mul_nonneg hw.le (mul_nonneg (hq.nonneg _) (pow_nonneg h0.le _))
  set r := exp (dnaFreeEnergy q w) * x with hr
  have hr1 : r < 1 := by
    rw [hr, ← lt_div_iff₀ h0, one_div, ← exp_log (inv_pos.2 h0), exp_lt_exp, log_inv]
    linarith
  have hur : ∀ N, u N ≤ r ^ N := fun N => by
    have h2 := exp_le_exp.2 ((tendsto_and_le hq hw).2 N)
    rw [exp_log (dnaPartition_pos hq hw N), exp_natCast_mul] at h2
    rw [hr, mul_pow]
    exact mul_le_mul_of_nonneg_right h2 (pow_nonneg h0.le N)
  have husum : Summable u := Summable.of_nonneg_of_le hu0 hur
    (summable_geometric_of_lt_one (by positivity) hr1)
  have hpsum : Summable p := hs.mul_left w
  have hp1 : ∑' k, p k = 1 := by rw [hp, tsum_mul_left, ← loopSum, h]
  have hrec : ∀ N, u (N + 1) = ∑ k ∈ range (N + 1), p k * u (N - k) := by
    intro N
    simp only [u, p, dnaPartition_succ, sum_mul]
    refine sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have h2 : x ^ (N + 1) = x ^ (k + 1) * x ^ (N - k) := by
      rw [← pow_add]; congr 1; lia
    rw [h2]
    ring
  have hcauchy := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (f := p) (g := u)
    (hpsum.congr fun k => (Real.norm_of_nonneg (hp0 k)).symm)
    (husum.congr fun k => (Real.norm_of_nonneg (hu0 k)).symm)
  rw [hp1, one_mul, ← tsum_congr hrec] at hcauchy
  have h3 := husum.tsum_eq_zero_add
  rw [← hcauchy] at h3
  have h4 : u 0 = 1 := by simp [u, dnaPartition_zero]
  rw [h4] at h3
  linarith

private theorem exists_loopSum_eq (hq : IsLoopWeight q) (hw : 0 < w) (h : criticalWeight q < w) :
    ∃ x ∈ Ioo (0 : ℝ) 1, w * loopSum q x = 1 := by
  obtain ⟨a, ha0, ha1, ha⟩ := exists_small hq w
  -- somewhere below one `w φ` exceeds one
  have hev : ∀ᶠ y in 𝓝[<] (1 : ℝ), 1 < w * loopSum q y := by
    have h0 : ∀ n, 0 ≤ q (n + 1) := fun n => hq.nonneg _
    have hid : Tendsto (fun y : ℝ => y) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
    by_cases hs : Summable fun n => q (n + 1)
    · have h1 := (hid.mul (tendsto_powerSeries_one h0 hs)).const_mul w
      rw [one_mul] at h1
      have h2 : 1 < w * ∑' n, q (n + 1) := by
        rw [criticalWeight, inv_lt_iff_one_lt_mul₀ (tsum_shift_pos hq hs)] at h
        exact h
      filter_upwards [h1.eventually_const_lt h2] with y hy
      rwa [loopSum_eq_mul]
    · have h1 := (hid.pos_mul_atTop one_pos
        (tendsto_powerSeries_one_atTop h0 (summable_shift hq) hs)).const_mul_atTop hw
      filter_upwards [h1.eventually_gt_atTop 1] with y hy
      rwa [loopSum_eq_mul]
  obtain ⟨b, hb, hab⟩ := (hev.and (Ioo_mem_nhdsLT ha1)).exists
  obtain ⟨y, hy, hyw⟩ := intermediate_value_Icc hab.1.le
    (((continuousOn_loopSum hq (ha0.trans hab.1).le hab.2).const_smul w).mono
      (Icc_subset_Icc_left ha0.le)) (⟨ha.le, hb.le⟩ : (1 : ℝ) ∈ Icc (w • loopSum q a)
        (w • loopSum q b))
  exact ⟨y, ⟨ha0.trans_le hy.1, hy.2.trans_lt hab.2⟩, hyw⟩

/-- **Above the critical weight** the free energy is positive and solves `w φ(e^{-G}) = 1`. -/
theorem dnaFreeEnergy_spec (hq : IsLoopWeight q) (hw : 0 < w) (h : criticalWeight q < w) :
    0 < dnaFreeEnergy q w ∧ w * loopSum q (exp (-dnaFreeEnergy q w)) = 1 := by
  obtain ⟨y, hy, hyw⟩ := exists_loopSum_eq hq hw h
  have hG := dnaFreeEnergy_eq_neg_log hq hw hy.1 hy.2 hyw
  rw [hG, neg_neg, exp_log hy.1]
  exact ⟨neg_pos.2 (log_neg hy.1 hy.2), hyw⟩

/-- The positive solution of `w φ(e^{-G}) = 1` is the free energy. -/
theorem dnaFreeEnergy_eq_of_loopSum (hq : IsLoopWeight q) (hw : 0 < w) {G : ℝ} (hG : 0 < G)
    (h : w * loopSum q (exp (-G)) = 1) : dnaFreeEnergy q w = G := by
  rw [dnaFreeEnergy_eq_neg_log hq hw (exp_pos _) (exp_lt_one_iff.2 (neg_neg_of_pos hG)) h,
    log_exp, neg_neg]

end PhysicsMath.SoftMatter.Polymers
