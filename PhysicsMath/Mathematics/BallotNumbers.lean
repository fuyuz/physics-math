module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# Ballot numbers

The ballot numbers are defined by `B 0 0 = 1` and `B (L+1) p = ∑_{q ≥ p-1} B L q` for `p ≥ 1`.
This file gives their closed form, how they are related to the Catalan numbers, and the behaviour
of `B L p / B L 1` for large `L`.

## Main definitions
- `ballotNumber L p`

## Main results
- `succ_mul_ballotNumber`: the closed form
- `ballotNumber_succ_one`: `B (n+1) 1 = catalan n`, and `sum_ballotNumber`: `∑_p B L p = catalan L`
- `two_pow_mul_ballotNumber_le`: `B L (p+1) / B L 1 ≤ (p+1) / 2^p`
- `tendsto_ballotNumber_div`: `B L (p+1) / B L 1 → (p+1) / 2^p`
- `tendsto_catalan_div`: `catalan L / catalan (L+m) → 4^(-m)`
- `tendsto_centralBinom_div_four_pow`
-/

@[expose] public section

open Finset Filter
open scoped Topology

namespace PhysicsMath

/-- The **ballot number** `B L p`: `B 0 0 = 1` and `B (L+1) (p+1) = ∑_{p ≤ q ≤ L} B L q`. -/
def ballotNumber : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | L + 1, p + 1 => ∑ q ∈ Ico p (L + 1), ballotNumber L q

theorem ballotNumber_succ_zero (L : ℕ) : ballotNumber (L + 1) 0 = 0 := by rw [ballotNumber]

theorem ballotNumber_succ_succ (L p : ℕ) :
    ballotNumber (L + 1) (p + 1) = ∑ q ∈ Ico p (L + 1), ballotNumber L q := by rw [ballotNumber]

theorem ballotNumber_of_lt {L p : ℕ} (h : L < p) : ballotNumber L p = 0 := by
  induction L generalizing p with
  | zero => obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'; rw [ballotNumber]
  | succ L ih =>
    obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt h)
    rw [ballotNumber_succ_succ]
    exact sum_eq_zero fun q hq => ih (by rw [mem_Ico] at hq; omega)

/-- `B (L+1) (p+1) = B L p + B (L+1) (p+2)`. -/
theorem ballotNumber_add (L p : ℕ) :
    ballotNumber (L + 1) (p + 1) = ballotNumber L p + ballotNumber (L + 1) (p + 2) := by
  rw [ballotNumber_succ_succ, ballotNumber_succ_succ]
  rcases lt_or_ge p (L + 1) with h | h
  · exact sum_eq_sum_Ico_succ_bot h _
  · rw [Ico_eq_empty_of_le h, Ico_eq_empty_of_le (by omega), ballotNumber_of_lt (by omega)]
    simp

/-- The ballot number as a difference of binomial coefficients. -/
private theorem ballotNumber_add_choose (L k p : ℕ) (h : p + k = L) :
    ballotNumber (L + 1) (p + 1) + (L + k).choose (L + 1) = (L + k).choose L := by
  induction L generalizing k p with
  | zero =>
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ k = 0 := by omega
    simp [ballotNumber]
  | succ L ih =>
    induction k generalizing p with
    | zero =>
      obtain rfl : p = L + 1 := by omega
      have h0 := ih 0 L rfl
      rw [add_zero, Nat.choose_succ_self, add_zero, Nat.choose_self] at h0
      rw [ballotNumber_add, ballotNumber_of_lt (p := L + 1 + 2) (by omega), h0]
      simp
    | succ k ihk =>
      have h1 : ballotNumber (L + 1 + 1) (p + 2) + (L + 1 + k).choose (L + 1 + 1)
          = (L + 1 + k).choose (L + 1) := ihk (p + 1) (by omega)
      rw [ballotNumber_add, show L + 1 + (k + 1) = L + 1 + k + 1 by omega,
        Nat.choose_succ_succ' (L + 1 + k) (L + 1), Nat.choose_succ_succ' (L + 1 + k) L]
      rcases p with _ | p
      · obtain rfl : k = L := by omega
        have h2 : (k + 1 + k).choose k = (k + 1 + k).choose (k + 1) := by
          rw [show k + 1 + k = 2 * k + 1 by ring, Nat.choose_symm_half]
        rw [ballotNumber_succ_zero]
        omega
      · have h2 := ih (k + 1) p (by omega)
        rw [show L + (k + 1) = L + 1 + k by omega] at h2
        omega

/-- **The closed form of the ballot numbers**,
`B (p+k+1) (p+1) = (p+1)/(p+k+1) · binom(p+2k, k)`. -/
theorem succ_mul_ballotNumber (p k : ℕ) :
    (p + k + 1) * ballotNumber (p + k + 1) (p + 1) = (p + 1) * (p + 2 * k).choose k := by
  have h := ballotNumber_add_choose (p + k) k p rfl
  have h1 := Nat.choose_succ_right_eq (p + k + k) (p + k)
  rw [show p + k + k - (p + k) = k by omega] at h1
  have h2 : (p + k + k).choose (p + k) = (p + 2 * k).choose k := by
    rw [show p + k + k = p + 2 * k by ring]
    exact Nat.choose_symm_of_eq_add (show p + 2 * k = (p + k) + k by ring)
  rw [← h2]
  have h3 := congrArg (fun m => (p + k + 1) * m) h
  simp only [mul_add] at h3
  rw [mul_comm (p + k + 1) ((p + k + k).choose (p + k + 1)), h1] at h3
  nlinarith

theorem ballotNumber_self (L : ℕ) : ballotNumber L L = 1 := by
  rcases L with _ | L
  · rw [ballotNumber]
  have h := succ_mul_ballotNumber L 0
  simp only [add_zero, mul_zero, Nat.choose_zero_right] at h
  exact Nat.eq_of_mul_eq_mul_left L.succ_pos h

/-- `B (n+1) 1` is the Catalan number `C_n`. -/
theorem ballotNumber_succ_one (n : ℕ) : ballotNumber (n + 1) 1 = catalan n := by
  have h := succ_mul_ballotNumber 0 n
  simp only [zero_add, one_mul] at h
  rw [← Nat.centralBinom_eq_two_mul_choose, ← succ_mul_catalan_eq_centralBinom] at h
  exact Nat.eq_of_mul_eq_mul_left n.succ_pos h

/-- The ballot numbers of one length add up to a Catalan number. -/
theorem sum_ballotNumber (L : ℕ) : ∑ p ∈ range (L + 1), ballotNumber L p = catalan L := by
  rw [← ballotNumber_succ_one, ballotNumber_succ_succ, range_eq_Ico]

/-! ### The ratios `B L p / B L 1` -/

private theorem ballotNumber_ratio (p k : ℕ) :
    ballotNumber (p + k + 2) (p + 2) * ((p + 1) * (p + 2 * k + 2))
      = ballotNumber (p + k + 2) (p + 1) * ((p + 2) * (k + 1)) := by
  have h1 := succ_mul_ballotNumber (p + 1) k
  have h2 := succ_mul_ballotNumber p (k + 1)
  have h3 := Nat.choose_mul_succ_eq (p + 2 * k + 1) k
  rw [show p + 1 + k + 1 = p + k + 2 by ring, show p + 1 + 1 = p + 2 by ring,
    show p + 1 + 2 * k = p + 2 * k + 1 by ring] at h1
  rw [show p + (k + 1) + 1 = p + k + 2 by ring] at h2
  have h4 : (p + 2 * (k + 1)).choose (k + 1) * (k + 1)
      = (p + 2 * k + 1).choose k * (p + 2 * k + 2) := by
    have := Nat.add_one_mul_choose_eq (p + 2 * k + 1) k
    rw [show p + 2 * (k + 1) = p + 2 * k + 1 + 1 by ring, ← this,
      show p + 2 * k + 1 + 1 = p + 2 * k + 2 by ring, mul_comm]
  refine Nat.eq_of_mul_eq_mul_left (show 0 < p + k + 2 by omega) ?_
  calc (p + k + 2) * (ballotNumber (p + k + 2) (p + 2) * ((p + 1) * (p + 2 * k + 2)))
      = ((p + k + 2) * ballotNumber (p + k + 2) (p + 2)) * ((p + 1) * (p + 2 * k + 2)) := by ring
    _ = (p + 2) * (p + 1) * ((p + 2 * k + 1).choose k * (p + 2 * k + 2)) := by rw [h1]; ring
    _ = ((p + 1) * (p + 2 * (k + 1)).choose (k + 1)) * ((p + 2) * (k + 1)) := by rw [← h4]; ring
    _ = (p + k + 2) * (ballotNumber (p + k + 2) (p + 1) * ((p + 2) * (k + 1))) := by
      rw [← h2]; ring

private theorem two_mul_ballotNumber_le (L p : ℕ) :
    2 * (p + 1) * ballotNumber L (p + 2) ≤ (p + 2) * ballotNumber L (p + 1) := by
  rcases lt_or_ge L (p + 2) with h | h
  · rw [ballotNumber_of_lt h, mul_zero]
    exact Nat.zero_le _
  obtain ⟨k, rfl⟩ : ∃ k, L = p + k + 2 := ⟨L - p - 2, by omega⟩
  refine Nat.le_of_mul_le_mul_right ?_ (show 0 < p + 2 * k + 2 by omega)
  calc 2 * (p + 1) * ballotNumber (p + k + 2) (p + 2) * (p + 2 * k + 2)
      = 2 * (ballotNumber (p + k + 2) (p + 2) * ((p + 1) * (p + 2 * k + 2))) := by ring
    _ = (p + 2) * ballotNumber (p + k + 2) (p + 1) * (2 * k + 2) := by
      rw [ballotNumber_ratio]; ring
    _ ≤ (p + 2) * ballotNumber (p + k + 2) (p + 1) * (p + 2 * k + 2) :=
      Nat.mul_le_mul_left _ (by omega)

/-- `B L (p+1) / B L 1 ≤ (p+1) / 2^p`. -/
theorem two_pow_mul_ballotNumber_le (L p : ℕ) :
    2 ^ p * ballotNumber L (p + 1) ≤ (p + 1) * ballotNumber L 1 := by
  induction p with
  | zero => simp
  | succ p ih =>
    refine Nat.le_of_mul_le_mul_left ?_ p.succ_pos
    calc (p + 1) * (2 ^ (p + 1) * ballotNumber L (p + 2))
        = 2 ^ p * (2 * (p + 1) * ballotNumber L (p + 2)) := by ring
      _ ≤ 2 ^ p * ((p + 2) * ballotNumber L (p + 1)) :=
        Nat.mul_le_mul_left _ (two_mul_ballotNumber_le L p)
      _ = (p + 2) * (2 ^ p * ballotNumber L (p + 1)) := by ring
      _ ≤ (p + 2) * ((p + 1) * ballotNumber L 1) := Nat.mul_le_mul_left _ ih
      _ = (p + 1) * ((p + 1 + 1) * ballotNumber L 1) := by ring

/-! ### Catalan numbers and central binomial coefficients -/

theorem catalan_cast_pos (n : ℕ) : (0 : ℝ) < catalan n := by
  have h : 0 < (n + 1) * catalan n :=
    succ_mul_catalan_eq_centralBinom n ▸ Nat.centralBinom_pos n
  exact_mod_cast Nat.pos_of_mul_pos_left h

theorem catalan_le_four_pow (n : ℕ) : (catalan n : ℝ) ≤ 4 ^ n := by
  have h : catalan n ≤ 4 ^ n := by
    calc catalan n ≤ (n + 1) * catalan n := Nat.le_mul_of_pos_left _ n.succ_pos
      _ = (2 * n).choose n := by
        rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose]
      _ ≤ 2 ^ (2 * n) := Nat.choose_le_two_pow _ _
      _ = 4 ^ n := by rw [pow_mul]; norm_num
  exact_mod_cast h

/-- `(n+2) C_{n+1} = 2 (2n+1) C_n`. -/
theorem succ_succ_mul_catalan_succ (n : ℕ) :
    (n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n := by
  refine Nat.eq_of_mul_eq_mul_left n.succ_pos ?_
  have h := Nat.succ_mul_centralBinom_succ n
  rw [← succ_mul_catalan_eq_centralBinom, ← succ_mul_catalan_eq_centralBinom] at h
  calc (n + 1) * ((n + 2) * catalan (n + 1))
      = (n + 1) * ((n + 1 + 1) * catalan (n + 1)) := rfl
    _ = 2 * (2 * n + 1) * ((n + 1) * catalan n) := h
    _ = (n + 1) * (2 * (2 * n + 1) * catalan n) := by ring

theorem catalan_le_succ (n : ℕ) : (catalan n : ℝ) ≤ catalan (n + 1) := by
  have h : catalan n ≤ catalan (n + 1) := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < n + 2 by omega)
    rw [succ_succ_mul_catalan_succ]
    rcases n with _ | n
    · simp
    · exact Nat.mul_le_mul_right _ (by omega)
  exact_mod_cast h

private theorem tendsto_catalan_div_succ :
    Tendsto (fun n => (catalan n : ℝ) / catalan (n + 1)) atTop (𝓝 (1 / 4)) := by
  have hlim : Tendsto (fun n : ℕ => (1 : ℝ) / 4 + (3 / 4) / (2 * (n : ℝ) + 1)) atTop
      (𝓝 (1 / 4)) := by
    simpa using (tendsto_const_nhds.div_atTop (Tendsto.atTop_add
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos) tendsto_const_nhds)).const_add
        ((1 : ℝ) / 4)
  refine hlim.congr fun n => ?_
  have h := congrArg (fun m : ℕ => (m : ℝ)) (succ_succ_mul_catalan_succ n)
  push_cast at h
  have h1 : (2 : ℝ) * n + 1 ≠ 0 := by positivity
  have h2 := (catalan_cast_pos (n + 1)).ne'
  field_simp
  linear_combination 2 * h

theorem tendsto_catalan_div (m : ℕ) :
    Tendsto (fun n => (catalan n : ℝ) / catalan (n + m)) atTop (𝓝 ((1 / 4) ^ m)) := by
  induction m with
  | zero => simp [(catalan_cast_pos _).ne']
  | succ m ih =>
    rw [pow_succ]
    refine (ih.mul ((tendsto_add_atTop_iff_nat m).2 tendsto_catalan_div_succ)).congr fun n => ?_
    rw [div_mul_div_cancel₀ (catalan_cast_pos (n + m)).ne', Nat.add_assoc]

theorem centralBinom_sq_mul_le (n : ℕ) : n.centralBinom ^ 2 * (2 * n + 1) ≤ 16 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < (n + 1) ^ 2 by positivity)
    have h := Nat.succ_mul_centralBinom_succ n
    calc (n + 1) ^ 2 * ((n + 1).centralBinom ^ 2 * (2 * (n + 1) + 1))
        = ((n + 1) * (n + 1).centralBinom) ^ 2 * (2 * n + 3) := by ring
      _ = 4 * ((2 * n + 1) * (2 * n + 3)) * (n.centralBinom ^ 2 * (2 * n + 1)) := by rw [h]; ring
      _ ≤ 4 * (4 * (n + 1) ^ 2) * 16 ^ n := by
        refine Nat.mul_le_mul (Nat.mul_le_mul_left _ ?_) ih
        nlinarith
      _ = (n + 1) ^ 2 * 16 ^ (n + 1) := by ring

theorem tendsto_centralBinom_div_four_pow :
    Tendsto (fun n => (n.centralBinom : ℝ) / 4 ^ n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => √(1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.sqrt
  refine squeeze_zero (fun n => by positivity) (fun n => Real.le_sqrt_of_sq_le ?_) h
  have h1 : (n.centralBinom : ℝ) ^ 2 * (2 * n + 1) ≤ 16 ^ n := by
    exact_mod_cast centralBinom_sq_mul_le n
  have h2 : ((4 : ℝ) ^ n) ^ 2 = 16 ^ n := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [div_pow, h2, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) h1
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- **The ratios of the ballot numbers**, `B L (p+1) / B L 1 → (p+1) / 2^p`. -/
theorem tendsto_ballotNumber_div (p : ℕ) :
    Tendsto (fun L => (ballotNumber L (p + 1) : ℝ) / ballotNumber L 1) atTop
      (𝓝 ((p + 1) / 2 ^ p)) := by
  induction p with
  | zero =>
    simp only [zero_add, Nat.cast_zero, pow_zero, div_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hL
    rw [ballotNumber_succ_one, div_self (catalan_cast_pos n).ne']
  | succ p ih =>
    rw [← tendsto_add_atTop_iff_nat (p + 2)] at ih ⊢
    have hratio : Tendsto (fun k : ℕ =>
        ((p : ℝ) + 2) * (k + 1) / ((p + 1) * (p + 2 * k + 2))) atTop
        (𝓝 (((p : ℝ) + 2) / (2 * (p + 1)))) := by
      have h0 : Tendsto (fun k : ℕ => (p : ℝ) / (p + 2 * k + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Tendsto.atTop_add (tendsto_atTop_add_const_left atTop (p : ℝ)
          (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)) tendsto_const_nhds)
      have h1 : Tendsto (fun k : ℕ => ((p : ℝ) + 2) / (2 * (p + 1))
          * (1 - (p : ℝ) / (p + 2 * k + 2))) atTop (𝓝 (((p : ℝ) + 2) / (2 * (p + 1)))) := by
        simpa using (h0.const_sub 1).const_mul (((p : ℝ) + 2) / (2 * (p + 1)))
      refine h1.congr fun k => ?_
      have h2 : (p : ℝ) + 2 * k + 2 ≠ 0 := by positivity
      field_simp
      ring
    have hlim : ((p : ℝ) + 1) / 2 ^ p * (((p : ℝ) + 2) / (2 * (p + 1)))
        = (((p + 1 : ℕ) : ℝ) + 1) / 2 ^ (p + 1) := by
      push_cast
      have h : (p : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [← hlim]
    refine (ih.mul hratio).congr fun k => ?_
    have h := congrArg (fun m : ℕ => (m : ℝ)) (ballotNumber_ratio p k)
    push_cast at h
    have h1 : (ballotNumber (p + k + 2) 1 : ℝ) ≠ 0 := by
      rw [ballotNumber_succ_one]
      exact (catalan_cast_pos _).ne'
    have h2 : ((p : ℝ) + 1) * (p + 2 * k + 2) ≠ 0 := by positivity
    rw [show k + (p + 2) = p + k + 2 by ring, show p + 1 + 1 = p + 2 by ring,
      div_mul_div_comm, div_eq_div_iff (mul_ne_zero h1 h2) h1]
    linear_combination (-(ballotNumber (p + k + 2) 1 : ℝ)) * h

end PhysicsMath
