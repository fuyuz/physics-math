module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Function.Iterate

/-!
# The survival probability of a lazy random walk

A walk on the natural numbers stays where it is with probability `1/2`, moves up or down by one with
probability `1/4` each, and is stopped at `0`. The probability that a walk which starts at `n` has
not been stopped after `t` steps is a sum of `2 n` binomial coefficients divided by `4 ^ t`. Pure
mathematics; no physical assumption is used.

## Main definitions
- `lazyStep g n`: the mean of `g` after one step from `n`

## Main results
- `iterate_lazyStep_survival`: the survival probability after `t` steps
- `iterate_lazyStep_survival_one`: from `1` it is `2 C(2t+2, t+1) / 4 ^ (t+1)`
- `iterate_lazyStep_natCast`: the walk is a martingale

## References
- W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, Ch. III
-/

@[expose] public section

open Finset

namespace PhysicsMath.Mathematics

/-- The mean of `g` after one step of the walk from `n`. -/
noncomputable def lazyStep (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then g 0 else (g (n - 1) + 2 * g n + g (n + 1)) / 4

/-- The mean position does not change. -/
theorem lazyStep_natCast : lazyStep (fun n : ℕ => (n : ℝ)) = fun n : ℕ => (n : ℝ) := by
  funext n
  cases n with
  | zero => simp [lazyStep]
  | succ n =>
    rw [lazyStep, ite_eq_right n.succ_ne_zero, Nat.add_sub_cancel]
    push_cast
    ring

theorem iterate_lazyStep_natCast (t : ℕ) :
    lazyStep^[t] (fun n : ℕ => (n : ℝ)) = fun n : ℕ => (n : ℝ) :=
  Function.iterate_fixed lazyStep_natCast t

theorem iterate_lazyStep_zero (g : ℕ → ℝ) (t : ℕ) : lazyStep^[t] g 0 = g 0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', lazyStep, ite_eq_left rfl, ih]

/-- The binomial coefficient `C(2 t, j)` for an integer `j`. -/
private def evenChoose (t : ℕ) (j : ℤ) : ℝ := if 0 ≤ j then ((2 * t).choose j.toNat : ℝ) else 0

private theorem evenChoose_natCast (t j : ℕ) : evenChoose t j = ((2 * t).choose j : ℝ) := by
  simp [evenChoose]

/-- Pascal's rule, twice. -/
private theorem evenChoose_succ (t : ℕ) (j : ℤ) :
    evenChoose (t + 1) j
      = evenChoose t j + 2 * evenChoose t (j - 1) + evenChoose t (j - 2) := by
  rcases lt_or_ge j 0 with h | h
  · simp only [evenChoose]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    ring
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
  match m with
  | 0 => simp [evenChoose]
  | 1 =>
    simp [evenChoose, Nat.mul_succ]
  | m + 2 =>
    rw [show ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) by omega,
      show ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) by omega]
    simp only [evenChoose_natCast]
    rw [Nat.mul_succ]
    simp only [Nat.choose_succ_succ', Nat.cast_add]
    ring

/-- The sum of `2 n` coefficients around the middle. -/
private def middle (t n : ℕ) : ℝ := ∑ i ∈ range (2 * n), evenChoose t (t - n + 1 + i)

private theorem middle_succ (t n : ℕ) :
    middle (t + 1) (n + 1) = middle t n + 2 * middle t (n + 1) + middle t (n + 2) := by
  set f : ℕ → ℝ := fun i => evenChoose t (t - n - 1 + i) with hf
  have h0 : middle t n = ∑ i ∈ range (2 * n), f (i + 2) :=
    sum_congr rfl fun i _ => congrArg (evenChoose t) (by push_cast; ring)
  have h1 : middle t (n + 1) = ∑ i ∈ range (2 * n + 2), f (i + 1) := by
    rw [middle, Nat.mul_succ]
    exact sum_congr rfl fun i _ => congrArg (evenChoose t) (by push_cast; ring)
  have h2 : middle t (n + 2) = ∑ i ∈ range (2 * n + 4), f i := by
    rw [middle, show 2 * (n + 2) = 2 * n + 4 by ring]
    exact sum_congr rfl fun i _ => congrArg (evenChoose t) (by push_cast; ring)
  have h : middle (t + 1) (n + 1)
      = ∑ i ∈ range (2 * n + 2), (f (i + 2) + 2 * f (i + 1) + f i) := by
    rw [middle, Nat.mul_succ]
    refine sum_congr rfl fun i _ => ?_
    rw [evenChoose_succ]
    simp only [hf]
    congr 1
    · congr 1
      · exact congrArg (evenChoose t) (by push_cast; ring)
      · exact congrArg (2 * evenChoose t ·) (by push_cast; ring)
    · exact congrArg (evenChoose t) (by push_cast; ring)
  have h3 : ∑ i ∈ range (2 * n + 2), f (i + 2)
      = ∑ i ∈ range (2 * n), f (i + 2) + f (2 * n + 2) + f (2 * n + 3) := by
    rw [sum_range_succ, sum_range_succ]
  have h4 : ∑ i ∈ range (2 * n + 4), f i
      = ∑ i ∈ range (2 * n + 2), f i + f (2 * n + 2) + f (2 * n + 3) := by
    rw [sum_range_succ, sum_range_succ]
  rw [h, h0, h1, h2, sum_add_distrib, sum_add_distrib, ← mul_sum, h3, h4]
  ring

/-- **The survival probability** of the walk from `n` after `t` steps. -/
theorem iterate_lazyStep_survival (t n : ℕ) :
    lazyStep^[t] (fun m => if m = 0 then 0 else 1) n
      = (∑ i ∈ range (2 * n),
          if 0 ≤ (t - n + 1 + i : ℤ) then ((2 * t).choose (t - n + 1 + i : ℤ).toNat : ℝ) else 0)
        / 4 ^ t := by
  suffices lazyStep^[t] (fun m => if m = 0 then 0 else 1) n = middle t n / 4 ^ t by
    simpa only [middle, evenChoose] using this
  induction t generalizing n with
  | zero =>
    cases n with
    | zero => simp [middle]
    | succ n =>
      have h : middle 0 (n + 1) = 1 := by
        rw [middle, sum_eq_single_of_mem n (mem_range.2 (by omega))]
        · simp [evenChoose]
        · intro i _ hi
          rw [evenChoose]
          split_ifs with h
          · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
          · rfl
      rw [h]
      simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    cases n with
    | zero => simp [lazyStep, ih, middle]
    | succ n =>
      rw [lazyStep, ite_eq_right n.succ_ne_zero, Nat.add_sub_cancel, ih, ih, ih, middle_succ,
        pow_succ]
      ring

/-- From `1` the walk survives `t` steps with the probability `2 C(2t+2, t+1) / 4 ^ (t+1)`. -/
theorem iterate_lazyStep_survival_one (t : ℕ) :
    lazyStep^[t] (fun m => if m = 0 then 0 else 1) 1
      = 2 * ((t + 1).centralBinom : ℝ) / 4 ^ (t + 1) := by
  have h : (t + 1).centralBinom = 2 * ((2 * t).choose t + (2 * t).choose (t + 1)) := by
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.mul_succ, Nat.choose_succ_succ',
      ← Nat.choose_symm_half, Nat.choose_succ_succ' (2 * t)]
    ring
  have e1 : (t : ℤ) - (1 : ℕ) + 1 + (0 : ℕ) = (t : ℕ) := by push_cast; ring
  have e2 : (t : ℤ) - (1 : ℕ) + 1 + (1 : ℕ) = (t + 1 : ℕ) := by push_cast; ring
  rw [iterate_lazyStep_survival, mul_one, sum_range_succ, sum_range_one, e1, e2,
    ite_eq_left (Int.natCast_nonneg _), ite_eq_left (Int.natCast_nonneg _), Int.toNat_natCast,
    Int.toNat_natCast, h, pow_succ]
  push_cast
  ring

end PhysicsMath.Mathematics
