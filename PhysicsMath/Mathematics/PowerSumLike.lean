module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Basic

/-!
# Sequences that behave like sums of powers

A function `f L = ∑ₐ sₐ^L` with `sₐ ≥ 0`, not all zero, satisfies four inequalities: it is
positive, `f (2L) ≤ (f L)²`, the defect of this inequality squares when `L` is doubled, and `log f`
is convex. Unlike the representation as a sum of powers, these four conditions are closed under
pointwise limits with a positive limit. Pure mathematics; no physical assumption is used.

## Main definitions
- `IsPowerSumLike f`

## Main results
- `sq_sum_sq_sub_sum_pow_four_le`: `(∑ w²)² - ∑ w⁴ ≤ ((∑ w)² - ∑ w²)² / 2` for `w ≥ 0`
- `isPowerSumLike_sum_pow`: sums of powers are power-sum-like
- `IsPowerSumLike.of_tendsto`: limits of power-sum-like functions are
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Finset Filter
open scoped Topology

variable {ι : Type*}

/-- The defect `(∑ w)² - ∑ w²` of the numbers `w²` is at most half the square of the defect of the
numbers `w`. -/
theorem sq_sum_sq_sub_sum_pow_four_le (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i ^ 2) ^ 2 - ∑ i ∈ s, w i ^ 4
      ≤ ((∑ i ∈ s, w i) ^ 2 - ∑ i ∈ s, w i ^ 2) ^ 2 / 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hws : ∀ i ∈ s, 0 ≤ w i := fun i hi => hw i (mem_insert_of_mem hi)
    have hx0 : 0 ≤ w x := hw x (mem_insert_self _ _)
    have hA : 0 ≤ ∑ i ∈ s, w i := sum_nonneg hws
    have hB := sum_sq_le_sq_sum_of_nonneg hws
    have h := ih hws
    rw [sum_insert hx, sum_insert hx, sum_insert hx]
    set A := ∑ i ∈ s, w i
    set B := ∑ i ∈ s, w i ^ 2
    set C := ∑ i ∈ s, w i ^ 4
    have h1 : 0 ≤ (A ^ 2 - B) * (w x * A) :=
      mul_nonneg (sub_nonneg.2 hB) (mul_nonneg hx0 hA)
    have h2 : w x ^ 2 * B ≤ w x ^ 2 * A ^ 2 := mul_le_mul_of_nonneg_left hB (sq_nonneg _)
    nlinarith

/-- `f`, used at arguments `L ≥ 1`, satisfies the inequalities of a sum `∑ₐ sₐ^L` of powers of
nonnegative numbers. -/
structure IsPowerSumLike (f : ℕ → ℝ) : Prop where
  /-- `f` is positive. -/
  pos : ∀ L, 1 ≤ L → 0 < f L
  /-- `f (2L) ≤ (f L)²`. -/
  le_sq : ∀ L, 1 ≤ L → f (2 * L) ≤ f L ^ 2
  /-- The defect of `le_sq` at `2L` is at most half the square of the defect at `L`. -/
  sq_sub_le : ∀ L, 1 ≤ L →
    f (2 * L) ^ 2 - f (2 * (2 * L)) ≤ (f L ^ 2 - f (2 * L)) ^ 2 / 2
  /-- `log f` is convex. -/
  sq_le_mul : ∀ L, 1 ≤ L → f (L + 1) ^ 2 ≤ f L * f (L + 2)

/-- A sum of powers of nonnegative numbers, not all zero, is power-sum-like. -/
theorem isPowerSumLike_sum_pow [Fintype ι] {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i)
    (h : ∃ i, s i ≠ 0) : IsPowerSumLike fun L => ∑ i, s i ^ L := by
  have h2 : ∀ L, ∑ i, s i ^ (2 * L) = ∑ i, (s i ^ L) ^ 2 := fun L =>
    sum_congr rfl fun i _ => by rw [← pow_mul, mul_comm]
  have h4 : ∀ L, ∑ i, s i ^ (2 * (2 * L)) = ∑ i, (s i ^ L) ^ 4 := fun L =>
    sum_congr rfl fun i _ => by
      rw [← pow_mul]
      congr 1
      ring
  refine ⟨fun L _ => ?_, fun L _ => ?_, fun L _ => ?_, fun L _ => ?_⟩
  · obtain ⟨i, hi⟩ := h
    exact sum_pos' (fun j _ => pow_nonneg (hs j) L)
      ⟨i, mem_univ i, pow_pos ((hs i).lt_of_ne' hi) L⟩
  · rw [h2]
    exact sum_sq_le_sq_sum_of_nonneg fun i _ => pow_nonneg (hs i) L
  · rw [h2, h4]
    exact sq_sum_sq_sub_sum_pow_four_le _ fun i _ => pow_nonneg (hs i) L
  · exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => pow_nonneg (hs i) L)
      (fun i _ => pow_nonneg (hs i) (L + 2)) fun i _ => by
        rw [← pow_mul, ← pow_add]
        exact le_of_eq (congrArg _ (by ring))

/-- A pointwise limit of power-sum-like functions with a positive limit is power-sum-like. It is
enough that the functions are power-sum-like eventually. -/
theorem IsPowerSumLike.of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {F : α → ℕ → ℝ}
    {f : ℕ → ℝ} (hF : ∀ᶠ n in l, IsPowerSumLike (F n))
    (h : ∀ L, 1 ≤ L → Tendsto (fun n => F n L) l (𝓝 (f L))) (hpos : ∀ L, 1 ≤ L → 0 < f L) :
    IsPowerSumLike f := by
  refine ⟨hpos, fun L hL => ?_, fun L hL => ?_, fun L hL => ?_⟩
  · exact le_of_tendsto_of_tendsto (h _ (by omega)) ((h L hL).pow 2)
      (hF.mono fun n hn => hn.le_sq L hL)
  · exact le_of_tendsto_of_tendsto (((h _ (by omega)).pow 2).sub (h _ (by omega)))
      (((((h L hL).pow 2).sub (h _ (by omega))).pow 2).div_const 2)
      (hF.mono fun n hn => hn.sq_sub_le L hL)
  · exact le_of_tendsto_of_tendsto ((h _ (by omega)).pow 2)
      ((h L hL).mul (h _ (by omega))) (hF.mono fun n hn => hn.sq_le_mul L hL)

end PhysicsMath.Mathematics
