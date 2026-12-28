module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Lower bounds for lattice sums of `1 / (a + b |q|²)`

Lower bounds, uniform in the spacing `2π/L`, for the sums of `1 / (a + b |q|²)` over the momenta
`q = 2πn/L` of a periodic lattice with `0 ≤ n_i ≤ L/2`, in one and two dimensions.

## Main results
- `le_sum_inv_add_sq`: in one dimension the sum is at least `L κ / (4πa)` if `b κ² ≤ a`, `κ ≤ π`
- `log_le_sum_inv_add_max_sq`: `∑_{i,j ≤ P} 1 / (a + c max(i,j)²) ≥ log (1 + c (P+1)² / a) / c`
-/

@[expose] public section

open Finset Real

namespace PhysicsMath.Mathematics

/-- In one dimension: the terms with `2πn/L ≤ κ` are at least `1/(2a)` each. -/
theorem le_sum_inv_add_sq {a b κ : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hκ : 0 ≤ κ) (hκπ : κ ≤ π)
    (h : b * κ ^ 2 ≤ a) {L : ℕ} (hL : 0 < L) :
    L * κ / (4 * π * a) ≤ ∑ n ∈ range (L / 2 + 1), (a + b * (2 * π / L * n) ^ 2)⁻¹ := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
  set P := ⌊(L : ℝ) * κ / (2 * π)⌋₊ with hP
  have hPle : (P : ℝ) ≤ L * κ / (2 * π) := Nat.floor_le (by positivity)
  have hPL : P ≤ L / 2 := by
    rw [Nat.le_div_iff_mul_le two_pos]
    have h1 : L * κ / (2 * π) ≤ (L : ℝ) / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      have := mul_le_mul_of_nonneg_left hκπ hL'.le
      linarith
    have h2 : (P : ℝ) * 2 ≤ L := by linarith
    exact_mod_cast h2
  have hterm : ∀ n ∈ range (P + 1), (2 * a)⁻¹ ≤ (a + b * (2 * π / L * n) ^ 2)⁻¹ := by
    intro n hn
    have hnP : (n : ℝ) ≤ L * κ / (2 * π) :=
      le_trans (Nat.cast_le.2 (Nat.le_of_lt_succ (mem_range.1 hn))) hPle
    have hq : 2 * π / L * n ≤ κ := by
      rw [le_div_iff₀ (by positivity)] at hnP
      rw [div_mul_eq_mul_div, div_le_iff₀ hL']
      linarith
    have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq 2) hb
    exact inv_anti₀ (add_pos_of_pos_of_nonneg ha (mul_nonneg hb (sq_nonneg _))) (by linarith)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.add_le_add_right hPL 1)) fun n _ _ =>
      inv_nonneg.2 (add_nonneg ha.le (mul_nonneg hb (sq_nonneg _))))
  refine le_trans ?_ (sum_le_sum hterm)
  rw [sum_const, card_range, nsmul_eq_mul, ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hfl : L * κ / (2 * π) ≤ ((P + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add_one]
    exact (Nat.lt_floor_add_one _).le
  rw [div_le_iff₀ (by positivity)] at hfl
  have := mul_le_mul_of_nonneg_left hfl (mul_nonneg zero_le_two ha.le)
  linear_combination this

/-- One step of the comparison of the sum over squares with the logarithm. -/
private theorem log_add_one_sq_le {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (m : ℕ) :
    log (a + c * ((m : ℝ) + 1) ^ 2) - log (a + c * (m : ℝ) ^ 2)
      ≤ c * ((2 * m + 1) / (a + c * (m : ℝ) ^ 2)) := by
  have h0 : 0 < a + c * (m : ℝ) ^ 2 := add_pos_of_pos_of_nonneg ha (by positivity)
  have h1 : 0 < a + c * ((m : ℝ) + 1) ^ 2 := add_pos_of_pos_of_nonneg ha (by positivity)
  rw [← log_div h1.ne' h0.ne']
  refine (log_le_sub_one_of_pos (div_pos h1 h0)).trans_eq ?_
  rw [div_sub_one h0.ne', mul_div_assoc']
  congr 1
  ring

/-- In two dimensions: the sum over the square `0 ≤ i, j ≤ P`, with `|n|²` bounded by the square
of the larger component, grows like a logarithm. -/
theorem log_le_sum_inv_add_max_sq {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (P : ℕ) :
    log (1 + c * ((P : ℝ) + 1) ^ 2 / a) / c
      ≤ ∑ i ∈ range (P + 1), ∑ j ∈ range (P + 1), (a + c * ((max i j : ℕ) : ℝ) ^ 2)⁻¹ := by
  -- the shell `max i j = m` has `2m + 1` points
  have hshell : ∀ Q : ℕ, ∑ i ∈ range Q, ∑ j ∈ range Q, (a + c * ((max i j : ℕ) : ℝ) ^ 2)⁻¹
      = ∑ m ∈ range Q, (2 * m + 1) / (a + c * (m : ℝ) ^ 2) := by
    intro Q
    induction Q with
    | zero => simp
    | succ Q ih =>
      have h1 : ∀ i ∈ range Q, (a + c * ((max i Q : ℕ) : ℝ) ^ 2)⁻¹
          = (a + c * (Q : ℝ) ^ 2)⁻¹ := fun i hi => by rw [max_eq_right (mem_range.1 hi).le]
      have h2 : ∀ j ∈ range Q, (a + c * ((max Q j : ℕ) : ℝ) ^ 2)⁻¹
          = (a + c * (Q : ℝ) ^ 2)⁻¹ := fun j hj => by rw [max_eq_left (mem_range.1 hj).le]
      rw [sum_range_succ (fun m : ℕ => (2 * (m : ℝ) + 1) / (a + c * (m : ℝ) ^ 2)), ← ih,
        sum_range_succ (fun i => ∑ j ∈ range (Q + 1), (a + c * ((max i j : ℕ) : ℝ) ^ 2)⁻¹)]
      simp only [sum_range_succ _ Q, sum_add_distrib, sum_congr rfl h1, sum_congr rfl h2,
        sum_const, card_range, nsmul_eq_mul, max_self]
      ring
  rw [hshell, div_le_iff₀' hc, mul_sum]
  have hlog : log (1 + c * ((P : ℝ) + 1) ^ 2 / a)
      = ∑ m ∈ range (P + 1), (log (a + c * ((m : ℝ) + 1) ^ 2) - log (a + c * (m : ℝ) ^ 2)) := by
    have h := sum_range_sub (fun m : ℕ => log (a + c * (m : ℝ) ^ 2)) (P + 1)
    simp only [Nat.cast_add_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero] at h
    rw [h, ← log_div (add_pos_of_pos_of_nonneg ha (by positivity)).ne' ha.ne', add_div,
      div_self ha.ne']
  rw [hlog]
  exact sum_le_sum fun m _ => log_add_one_sq_le ha hc.le m

end PhysicsMath.Mathematics
