module

public import Mathlib.Algebra.Field.NegOnePow
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Zeros of antiperiodic functions

A continuous function with `f (x + h) = -f x` has a zero in every interval `[a, a + h)`.

## Main results
- `exists_mem_Ico_eq_zero_of_antiperiodic`
- `exists_strictMono_zeros`: with `h = π/n` there are `2n` zeros in `[0, 2π)`, one in each sector
- `even_of_periodic_pi`: if moreover `f` has the period `π` and is not zero, then `n` is even
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Set Function Real

variable {f : ℝ → ℝ}

/-- A continuous function that changes its sign under the shift by `h > 0` has a zero in every
interval `[a, a + h)`. -/
theorem exists_mem_Ico_eq_zero_of_antiperiodic (hf : Continuous f) {h : ℝ} (hh : 0 < h)
    (ha : Antiperiodic f h) (a : ℝ) : ∃ x ∈ Ico a (a + h), f x = 0 := by
  rcases eq_or_ne (f a) 0 with h0 | h0
  · exact ⟨a, ⟨le_rfl, lt_add_of_pos_right a hh⟩, h0⟩
  have hmem : (0 : ℝ) ∈ uIcc (f a) (f (a + h)) := by
    rw [ha a, mem_uIcc]
    rcases le_total (f a) 0 with s | s
    · exact .inl ⟨s, neg_nonneg.2 s⟩
    · exact .inr ⟨neg_nonpos.2 s, s⟩
  obtain ⟨x, hx, hx0⟩ := intermediate_value_uIcc hf.continuousOn hmem
  rw [uIcc_of_le (le_add_of_nonneg_right hh.le)] at hx
  refine ⟨x, ⟨hx.1, lt_of_le_of_ne hx.2 fun e => h0 ?_⟩, hx0⟩
  rwa [e, ha a, neg_eq_zero] at hx0

/-- A continuous function with `f (x + π/n) = -f x` has at least `2n` zeros on the circle, the
`j`-th of them in the sector `[jπ/n, (j + 1)π/n)`. -/
theorem exists_strictMono_zeros (hf : Continuous f) {n : ℕ} (hn : n ≠ 0)
    (ha : Antiperiodic f (π / n)) :
    ∃ x : Fin (2 * n) → ℝ, StrictMono x ∧ (∀ j, x j ∈ Ico 0 (2 * π)) ∧ (∀ j, f (x j) = 0)
      ∧ ∀ j : Fin (2 * n), x j ∈ Ico (j.val * (π / n)) (j.val * (π / n) + π / n) := by
  have hh : 0 < π / n := div_pos pi_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))
  choose x hx hx0 using fun j : Fin (2 * n) =>
    exists_mem_Ico_eq_zero_of_antiperiodic hf hh ha (j.val * (π / n))
  have step : ∀ i j : ℕ, i < j → (i : ℝ) * (π / n) + π / n ≤ j * (π / n) := by
    intro i j hij
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    nlinarith
  refine ⟨x, fun i j hij => ?_, fun j => ⟨?_, ?_⟩, hx0, hx⟩
  · exact (hx i).2.trans_le ((step _ _ hij).trans (hx j).1)
  · exact le_trans (by positivity) (hx j).1
  · refine (hx j).2.trans_le ((step _ _ j.isLt).trans_eq ?_)
    push_cast
    field_simp

/-- A function with `f (x + π/n) = -f x` and `f (x + π) = f x` that does not vanish identically
has an even `n`. -/
theorem even_of_periodic_pi {n : ℕ} (hn : n ≠ 0) (ha : Antiperiodic f (π / n))
    (hp : Periodic f π) (h0 : ∃ x, f x ≠ 0) : Even n := by
  obtain ⟨x, hx⟩ := h0
  by_contra hodd
  have h : (n : ℝ) * (π / n) = π := mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn)
  have key : f (x + n * (π / n)) = -f x := by
    rw [ha.add_nat_mul_eq, (Nat.not_even_iff_odd.1 hodd).neg_one_pow, neg_one_mul]
  rw [h, hp x] at key
  exact hx (by linarith)

end PhysicsMath.Mathematics
