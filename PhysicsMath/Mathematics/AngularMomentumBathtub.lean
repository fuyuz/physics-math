module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.RCLike.Basic

/-!
# A bathtub principle for the weights `2l + 1`

For `0 ≤ x_l ≤ 1` with `N = ∑ (2l+1) x_l`, the sum `∑ (2l+1) l(l+1) x_l` is at least
`N(N-1)/2`: it is smallest if the first degrees are filled completely up to a sharp edge, and for
such `x` with `x_l = 1`, `l < m`, equality holds. Pure mathematics; no physical assumption is
used.

## Main results
- `sum_range_two_mul_add_one`
- `sum_range_two_mul_add_one_mul`
- `le_tsum_two_mul_add_one_mul`

## References
- E. H. Lieb, M. Loss, *Analysis*, Theorem 1.14 (the bathtub principle)
-/

@[expose] public section

open Finset

namespace PhysicsMath.Mathematics

theorem sum_range_two_mul_add_one (m : ℕ) :
    ∑ l ∈ range m, (2 * (l : ℝ) + 1) = (m : ℝ) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

/-- Equality for the degrees below `m`: `∑_{l<m} (2l+1) l(l+1) = m²(m² - 1)/2`. -/
theorem sum_range_two_mul_add_one_mul (m : ℕ) :
    ∑ l ∈ range m, (2 * (l : ℝ) + 1) * (l * (l + 1)) = (m : ℝ) ^ 2 * ((m : ℝ) ^ 2 - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

/-- **The bathtub principle**: for `0 ≤ x_l ≤ 1` and `N = ∑ (2l+1) x_l`,
`∑ (2l+1) l(l+1) x_l ≥ N(N-1)/2`. -/
theorem le_tsum_two_mul_add_one_mul {x : ℕ → ℝ} (h0 : ∀ l, 0 ≤ x l) (h1 : ∀ l, x l ≤ 1)
    (hs : Summable fun l : ℕ => (2 * (l : ℝ) + 1) * (l * (l + 1)) * x l) :
    (∑' l : ℕ, (2 * (l : ℝ) + 1) * x l) * ((∑' l : ℕ, (2 * (l : ℝ) + 1) * x l) - 1) / 2
      ≤ ∑' l : ℕ, (2 * (l : ℝ) + 1) * (l * (l + 1)) * x l := by
  have hpos : ∀ l : ℕ, 0 ≤ (2 * (l : ℝ) + 1) * x l := fun l =>
    mul_nonneg (by positivity) (h0 l)
  have hN : Summable fun l : ℕ => (2 * (l : ℝ) + 1) * x l := by
    refine (summable_nat_add_iff 1).1 (.of_nonneg_of_le (fun l => hpos _) (fun l => ?_)
      ((summable_nat_add_iff 1).2 hs))
    have : (1 : ℝ) ≤ (l + 1 : ℕ) * ((l + 1 : ℕ) + 1) := by
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) l]
    rw [mul_right_comm]
    exact le_mul_of_one_le_right (hpos _) this
  set N := ∑' l : ℕ, (2 * (l : ℝ) + 1) * x l with hNdef
  have hN0 : 0 ≤ N := tsum_nonneg hpos
  -- the edge
  set m := ⌊√N⌋₊ with hm
  set r := N - (m : ℝ) ^ 2 with hr
  have hm1 : (m : ℝ) ^ 2 ≤ N := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg m) (Nat.floor_le (Real.sqrt_nonneg N)) 2
    rwa [Real.sq_sqrt hN0] at this
  have hm2 : N < ((m : ℝ) + 1) ^ 2 := by
    have := pow_lt_pow_left₀ (Nat.lt_floor_add_one (√N)) (Real.sqrt_nonneg N) two_ne_zero
    rwa [Real.sq_sqrt hN0] at this
  set y : ℕ → ℝ := fun l => if l < m then 1 else if l = m then r / (2 * m + 1) else 0 with hy
  have hysupp : ∀ (g : ℕ → ℝ), ∀ l ∉ range (m + 1), g l * y l = 0 := fun g l hl => by
    have hl' : ¬ l < m + 1 := by rwa [mem_range] at hl
    simp [hy, show ¬ l < m by omega, show l ≠ m by omega]
  have hsum : ∀ g : ℕ → ℝ, ∑ l ∈ range (m + 1), g l * y l
      = ∑ l ∈ range m, g l + g m * (r / (2 * m + 1)) := fun g => by
    rw [sum_range_succ]
    congr 1
    · exact sum_congr rfl fun l hl => by simp [hy, mem_range.1 hl]
    · simp [hy]
  have hy1 : HasSum (fun l : ℕ => (2 * (l : ℝ) + 1) * y l) N := by
    have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
      (hysupp fun l => 2 * (l : ℝ) + 1)
    rw [hsum, sum_range_two_mul_add_one, mul_div_cancel₀ _ (by positivity), hr,
      add_sub_cancel] at h
    exact h
  have hy2 : HasSum (fun l : ℕ => (2 * (l : ℝ) + 1) * (l * (l + 1)) * y l)
      ((m : ℝ) ^ 2 * ((m : ℝ) ^ 2 - 1) / 2 + r * (m * (m + 1))) := by
    have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
      (hysupp fun l => (2 * (l : ℝ) + 1) * (l * (l + 1)))
    rw [hsum, sum_range_two_mul_add_one_mul] at h
    have e : (2 * (m : ℝ) + 1) * (m * (m + 1)) * (r / (2 * m + 1)) = r * (m * (m + 1)) := by
      field_simp
    rwa [e] at h
  -- every term of `∑ (2l+1) (l(l+1) - m(m+1)) (x_l - y_l)` is nonnegative
  have hkey := ((hs.hasSum.sub hy2).sub ((hN.hasSum.sub hy1).mul_left ((m : ℝ) * (m + 1))))
  rw [← hNdef, sub_self, mul_zero, sub_zero] at hkey
  have hnonneg := hkey.nonneg fun l => by
    have e : (2 * (l : ℝ) + 1) * (l * (l + 1)) * x l - (2 * (l : ℝ) + 1) * (l * (l + 1)) * y l
        - (m : ℝ) * (m + 1) * ((2 * (l : ℝ) + 1) * x l - (2 * (l : ℝ) + 1) * y l)
        = (2 * (l : ℝ) + 1) * (((l : ℝ) - m) * (l + m + 1) * (x l - y l)) := by ring
    rw [e]
    refine mul_nonneg (by positivity) ?_
    rcases lt_trichotomy l m with h | h | h
    · have h' : (l : ℝ) - m ≤ 0 := sub_nonpos.2 (by exact_mod_cast h.le)
      have hxy : x l - y l ≤ 0 := by simp [hy, h, h1 l]
      exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg h' (by positivity)) hxy
    · simp [h]
    · have h' : (0 : ℝ) ≤ (l : ℝ) - m := sub_nonneg.2 (by exact_mod_cast h.le)
      have hxy : 0 ≤ x l - y l := by
        simp [hy, show ¬ l < m by omega, show l ≠ m by omega, h0 l]
      exact mul_nonneg (mul_nonneg h' (by positivity)) hxy
  -- the filled degrees give at least `N(N-1)/2`
  have hrm : r ≤ 2 * m + 1 := by
    rw [hr]
    linear_combination hm2.le
  have hr0 : 0 ≤ r := sub_nonneg.2 hm1
  have hNr : N = (m : ℝ) ^ 2 + r := by rw [hr, add_sub_cancel]
  rw [hNr]
  nlinarith [mul_nonneg hr0 (sub_nonneg.2 hrm)]

end PhysicsMath.Mathematics
