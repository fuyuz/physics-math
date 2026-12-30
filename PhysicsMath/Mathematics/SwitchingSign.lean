module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# A sign that flips at given times

`switchSign a n` is the function that takes the values `±1`, is `1` after the last of the times
`a 0, …, a (n - 1)` and changes its sign at each of them. Pure mathematics; no physical assumption
is used.

## Main definitions
- `switchSign a n`
- `switchedPhase a ω n T`: the integral of `ω` from `0` to `T`, negated at each of the times `a j`

## Main results
- `switchedPhase_eq_integral`: `switchedPhase a ω n T = ∫₀ᵀ switchSign a n s ω s ds`
-/

@[expose] public section

open MeasureTheory Set

namespace PhysicsMath.Mathematics

/-- The sign that is `1` after the last of the first `n` times `a j` and flips at each of them. -/
noncomputable def switchSign (a : ℕ → ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  ∏ j ∈ Finset.range n, if s < a j then -1 else 1

variable {a : ℕ → ℝ} {n : ℕ}

@[simp]
theorem switchSign_zero (a : ℕ → ℝ) (s : ℝ) : switchSign a 0 s = 1 := by simp [switchSign]

theorem switchSign_succ (a : ℕ → ℝ) (n : ℕ) (s : ℝ) :
    switchSign a (n + 1) s = switchSign a n s * if s < a n then -1 else 1 :=
  Finset.prod_range_succ _ _

theorem abs_switchSign (a : ℕ → ℝ) (n : ℕ) (s : ℝ) : |switchSign a n s| = 1 := by
  rw [switchSign, Finset.abs_prod]
  refine Finset.prod_eq_one fun j _ => ?_
  split_ifs <;> simp

theorem measurable_switchSign (a : ℕ → ℝ) (n : ℕ) : Measurable (switchSign a n) := by
  unfold switchSign
  refine Finset.measurable_fun_prod _ fun j _ => ?_
  exact Measurable.ite measurableSet_Iio measurable_const measurable_const

theorem intervalIntegrable_switchSign_mul {ω : ℝ → ℝ} {x y : ℝ}
    (hω : IntervalIntegrable ω volume x y) :
    IntervalIntegrable (fun s => switchSign a n s * ω s) volume x y := by
  rw [intervalIntegrable_iff] at hω ⊢
  refine hω.bdd_mul (c := 1) (measurable_switchSign a n).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_switchSign]

theorem intervalIntegrable_switchSign (a : ℕ → ℝ) (n : ℕ) (x y : ℝ) :
    IntervalIntegrable (switchSign a n) volume x y := by
  have h := intervalIntegrable_switchSign_mul (a := a) (n := n)
    (intervalIntegrable_const (μ := volume) (a := x) (b := y) (c := (1 : ℝ)))
  simpa only [mul_one] using h

/-- The integral of `ω` from `0` to `T`, negated at each of the first `n` times `a j`. -/
noncomputable def switchedPhase (a : ℕ → ℝ) (ω : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, T => ∫ s in 0..T, ω s
  | n + 1, T => -switchedPhase a ω n (a n) + ∫ s in a n..T, ω s

/-- For increasing times `0 ≤ a 0 ≤ a 1 ≤ ⋯` before `T`, the phase is `∫₀ᵀ switchSign · ω`. -/
theorem switchedPhase_eq_integral (ha : Monotone a) (h0 : 0 ≤ a 0) {ω : ℝ → ℝ}
    (hω : ∀ x y, IntervalIntegrable ω volume x y) {T : ℝ} (hT : ∀ j < n, a j ≤ T) :
    switchedPhase a ω n T = ∫ s in 0..T, switchSign a n s * ω s := by
  induction n generalizing T with
  | zero => simp [switchedPhase]
  | succ n ih =>
    have han : 0 ≤ a n := h0.trans (ha n.zero_le)
    have haT : a n ≤ T := hT n n.lt_succ_self
    have h1 : ∫ s in 0..a n, switchSign a (n + 1) s * ω s
        = -∫ s in 0..a n, switchSign a n s * ω s := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (a n))] with s hs hmem
      rw [uIoc_of_le han] at hmem
      rw [switchSign_succ, ite_eq_left (lt_of_le_of_ne hmem.2 hs)]
      ring
    have h2 : ∫ s in a n..T, switchSign a (n + 1) s * ω s = ∫ s in a n..T, ω s := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs => ?_)
      rw [uIoc_of_le haT] at hs
      have h : switchSign a (n + 1) s = 1 := by
        refine Finset.prod_eq_one fun j hj => ite_eq_right (not_lt.2 ?_)
        exact (ha (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).trans hs.1.le
      rw [h, one_mul]
    rw [switchedPhase, ih fun j hj => ha hj.le,
      ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_switchSign_mul (hω 0 (a n)))
        (intervalIntegrable_switchSign_mul (hω (a n) T)), h1, h2]

/-! ### Equally spaced times -/

/-- The times `τ, 3τ, 5τ, …`. -/
noncomputable def oddTimes (τ : ℝ) (j : ℕ) : ℝ := (2 * j + 1) * τ

theorem monotone_oddTimes {τ : ℝ} (hτ : 0 ≤ τ) : Monotone (oddTimes τ) := fun i j h => by
  have : (i : ℝ) ≤ j := Nat.cast_le.2 h
  unfold oddTimes
  exact mul_le_mul_of_nonneg_right (by linarith) hτ

theorem oddTimes_le {τ : ℝ} (hτ : 0 ≤ τ) {j n : ℕ} (hj : j < n) : oddTimes τ j ≤ 2 * n * τ := by
  have : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  unfold oddTimes
  exact mul_le_mul_of_nonneg_right (by linarith) hτ

/-- Shifting the time by `2τ` removes one of the odd times. -/
theorem switchSign_oddTimes_add {τ s : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) (n : ℕ) :
    switchSign (oddTimes τ) (n + 1) (s + 2 * τ) = switchSign (oddTimes τ) n s := by
  rw [switchSign, Finset.prod_range_succ']
  have h0 : ¬ s + 2 * τ < oddTimes τ 0 := by
    simp only [oddTimes, Nat.cast_zero, mul_zero, zero_add, one_mul, not_lt]
    linarith
  rw [ite_eq_right h0, mul_one]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h : s + 2 * τ < oddTimes τ (j + 1) ↔ s < oddTimes τ j := by
    have e : oddTimes τ (j + 1) = oddTimes τ j + 2 * τ := by
      unfold oddTimes
      push_cast
      ring
    rw [e, add_lt_add_iff_right]
  simp only [h]

/-- In the first period only the first of the odd times lies ahead or behind. -/
theorem switchSign_oddTimes_first {τ s : ℝ} (hτ : 0 ≤ τ) (hs : s < 2 * τ) (n : ℕ) :
    switchSign (oddTimes τ) (n + 1) s = (-1) ^ n * if s < τ then -1 else 1 := by
  rw [switchSign, Finset.prod_range_succ']
  have h0 : oddTimes τ 0 = τ := by simp [oddTimes]
  have h : ∀ j ∈ Finset.range n, (if s < oddTimes τ (j + 1) then (-1 : ℝ) else 1) = -1 := by
    refine fun j _ => ite_eq_left (hs.trans_le ?_)
    have h1 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h2 := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ 2 * j + 3) hτ
    have e : oddTimes τ (j + 1) = (2 * j + 3) * τ := by
      unfold oddTimes
      push_cast
      ring
    rwa [e]
  rw [h0, Finset.prod_congr rfl h, Finset.prod_const, Finset.card_range]

/-- The integral of the sign from `s` to the end `2nτ`. -/
noncomputable def switchRemainder (τ : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  ∫ u in s..2 * n * τ, switchSign (oddTimes τ) n u

theorem continuous_switchRemainder (τ : ℝ) (n : ℕ) : Continuous (switchRemainder τ n) := by
  have h := intervalIntegral.continuous_primitive (μ := volume)
    (fun x y => intervalIntegrable_switchSign (oddTimes τ) n x y) (2 * n * τ)
  refine h.neg.congr fun s => ?_
  rw [Pi.neg_apply, switchRemainder, intervalIntegral.integral_symm (2 * n * τ) s]

theorem switchRemainder_add {τ s : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) (hsn : s ≤ 2 * n * τ) :
    switchRemainder τ (n + 1) (s + 2 * τ) = switchRemainder τ n s := by
  have e : 2 * ((n + 1 : ℕ) : ℝ) * τ = 2 * n * τ + 2 * τ := by
    push_cast
    ring
  rw [switchRemainder, switchRemainder, e, ← intervalIntegral.integral_comp_add_right]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le hsn] at hu
  exact switchSign_oddTimes_add hτ (hs.trans hu.1) n

private theorem integral_firstSign {τ s : ℝ} (hs : s ∈ Icc 0 (2 * τ)) :
    ∫ u in s..2 * τ, (if u < τ then (-1 : ℝ) else 1) = τ - |s - τ| := by
  have hint : ∀ x y : ℝ, IntervalIntegrable (fun u => if u < τ then (-1 : ℝ) else 1)
      volume x y := fun x y => by
    refine Monotone.intervalIntegrable fun u v huv => ?_
    split_ifs with h1 h2 h2
    · exact le_rfl
    · norm_num
    · exact absurd (huv.trans_lt h2) h1
    · exact le_rfl
  have hneg : ∀ x, x ≤ τ → ∫ u in x..τ, (if u < τ then (-1 : ℝ) else 1) = -(τ - x) := by
    intro x hx
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (-1 : ℝ)),
      intervalIntegral.integral_const, smul_eq_mul, mul_neg_one]
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton τ)] with u hu hmem
    rw [uIoc_of_le hx] at hmem
    exact ite_eq_left (lt_of_le_of_ne hmem.2 hu)
  have hpos : ∀ x y, τ ≤ x → x ≤ y → ∫ u in x..y, (if u < τ then (-1 : ℝ) else 1) = y - x := by
    intro x y hx hxy
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)),
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
    intro u hu
    rw [uIcc_of_le hxy] at hu
    exact ite_eq_right (not_lt.2 (hx.trans hu.1))
  have hτ : 0 ≤ τ := by
    have := hs.1.trans hs.2
    linarith
  rcases le_total s τ with h | h
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hint s τ) (hint τ _), hneg s h,
      hpos τ (2 * τ) le_rfl (by linarith), abs_of_nonpos (by linarith : s - τ ≤ 0)]
    ring
  · rw [hpos s (2 * τ) h hs.2, abs_of_nonneg (by linarith : 0 ≤ s - τ)]
    ring

/-- After a whole number of periods the sign has been `1` as long as `-1`. -/
theorem switchRemainder_zero_eq {τ : ℝ} (hτ : 0 ≤ τ) (n : ℕ) : switchRemainder τ n 0 = 0 ∧
    ∀ s ∈ Icc 0 (2 * τ), switchRemainder τ (n + 1) s = (-1) ^ n * (τ - |s - τ|) := by
  have step : ∀ m : ℕ, switchRemainder τ m 0 = 0 →
      ∀ s ∈ Icc 0 (2 * τ), switchRemainder τ (m + 1) s = (-1) ^ m * (τ - |s - τ|) := by
    intro m hm s hs
    have h2 : switchRemainder τ (m + 1) (2 * τ) = 0 := by
      have h := switchRemainder_add (n := m) (s := 0) hτ le_rfl
        (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg m)) hτ)
      rwa [zero_add, hm] at h
    have h3 : switchRemainder τ (m + 1) s
        = (∫ u in s..2 * τ, switchSign (oddTimes τ) (m + 1) u)
          + switchRemainder τ (m + 1) (2 * τ) :=
      (intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_switchSign _ _ _ _)
        (intervalIntegrable_switchSign _ _ _ _)).symm
    rw [h3, h2, add_zero, ← integral_firstSign hs, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (2 * τ))] with u hu hmem
    rw [uIoc_of_le hs.2] at hmem
    exact switchSign_oddTimes_first hτ (lt_of_le_of_ne hmem.2 hu) m
  have zero : ∀ m : ℕ, switchRemainder τ m 0 = 0 := by
    intro m
    induction m with
    | zero => simp [switchRemainder]
    | succ m ih =>
      rw [step m ih 0 ⟨le_rfl, by linarith⟩, zero_sub, abs_neg, abs_of_nonneg hτ, sub_self,
        mul_zero]
  exact ⟨zero n, step n (zero n)⟩

/-- **The integral of the square** of `switchRemainder` over `n` periods is `n · 2τ³/3`. -/
theorem integral_sq_switchRemainder {τ : ℝ} (hτ : 0 ≤ τ) (n : ℕ) :
    ∫ s in 0..2 * n * τ, switchRemainder τ n s ^ 2 = n * (2 * τ ^ 3 / 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc : ∀ m x y, IntervalIntegrable (fun s => switchRemainder τ m s ^ 2) volume x y :=
      fun m x y => ((continuous_switchRemainder τ m).pow 2).intervalIntegrable x y
    have hfirst : ∫ s in 0..2 * τ, switchRemainder τ (n + 1) s ^ 2 = 2 * τ ^ 3 / 3 := by
      have h : ∫ s in 0..2 * τ, switchRemainder τ (n + 1) s ^ 2
          = ∫ s in 0..2 * τ, (s - τ) ^ 2 - 2 * τ * |s - τ| + τ ^ 2 := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ 2 * τ)] at hs
        have h1 : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
        simp only [(switchRemainder_zero_eq hτ n).2 s hs, mul_pow, h1, one_mul]
        rw [← sq_abs (s - τ)]
        ring
      have habs : ∫ s in 0..2 * τ, |s - τ| = τ ^ 2 := by
        have hi : ∀ x y : ℝ, IntervalIntegrable (fun s => |s - τ|) volume x y := fun x y =>
          (by fun_prop : Continuous fun s : ℝ => |s - τ|).intervalIntegrable x y
        have h1 : ∫ s in 0..τ, |s - τ| = ∫ s in 0..τ, (τ - s) := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [uIcc_of_le hτ] at hs
          simp only [abs_of_nonpos (sub_nonpos.2 hs.2), neg_sub]
        have h2 : ∫ s in τ..2 * τ, |s - τ| = ∫ s in τ..2 * τ, (s - τ) := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [uIcc_of_le (by linarith : τ ≤ 2 * τ)] at hs
          exact abs_of_nonneg (sub_nonneg.2 hs.1)
        rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 τ) (hi τ _), h1, h2,
          intervalIntegral.integral_sub intervalIntegrable_const
            intervalIntegral.intervalIntegrable_id,
          intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id
            intervalIntegrable_const,
          integral_id, integral_id, intervalIntegral.integral_const,
          intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
        ring
      have i1 : IntervalIntegrable (fun s => (s - τ) ^ 2) volume 0 (2 * τ) :=
        (by fun_prop : Continuous fun s : ℝ => (s - τ) ^ 2).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun s => 2 * τ * |s - τ|) volume 0 (2 * τ) :=
        (by fun_prop : Continuous fun s : ℝ => 2 * τ * |s - τ|).intervalIntegrable _ _
      rw [h, intervalIntegral.integral_add (i1.sub i2) intervalIntegrable_const,
        intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul, habs,
        intervalIntegral.integral_comp_sub_right (fun s => s ^ 2), integral_pow,
        intervalIntegral.integral_const, smul_eq_mul]
      push_cast
      ring
    have hrest : ∫ s in 2 * τ..2 * ((n + 1 : ℕ) : ℝ) * τ, switchRemainder τ (n + 1) s ^ 2
        = n * (2 * τ ^ 3 / 3) := by
      have e : 2 * ((n + 1 : ℕ) : ℝ) * τ = 2 * n * τ + 2 * τ := by
        push_cast
        ring
      have h := intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * n * τ)
        (fun s => switchRemainder τ (n + 1) s ^ 2) (2 * τ)
      rw [zero_add] at h
      rw [e, ← h, ← ih]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg n)) hτ)] at hs
      simp only [switchRemainder_add hτ hs.1 hs.2]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc _ 0 (2 * τ)) (hc _ (2 * τ) _),
      hfirst, hrest]
    push_cast
    ring

end PhysicsMath.Mathematics
