module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Dist

/-!
# Exponential sums over a cube in any dimension

The sum of `2^{-|x - y|₁}` over the points `x` of the cube `{0, …, N-1}^d` is at most `3^d`,
whatever the side `N`.

## Main results
- `sum_half_pow_dist_le`, `sum_cube_half_pow_le`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Finset

/-- `∑_{a < N} 2^{-|a - b|} ≤ 3`. -/
theorem sum_half_pow_dist_le (N b : ℕ) :
    ∑ a ∈ range N, (1 / 2 : ℝ) ^ Nat.dist a b ≤ 3 := by
  have hgeo : ∀ (s : Finset ℕ) (f : ℕ → ℕ), Set.InjOn f s →
      ∑ a ∈ s, (1 / 2 : ℝ) ^ f a ≤ 2 := by
    intro s f hf
    rw [← sum_image (f := fun k => (1 / 2 : ℝ) ^ k) hf]
    obtain ⟨M, hM⟩ := (s.image f).exists_nat_subset_range
    exact (sum_le_sum_of_subset_of_nonneg hM fun k _ _ => by positivity).trans
      (sum_geometric_two_le M)
  rw [← sum_filter_add_sum_filter_not (range N) (fun a => a ≤ b)]
  have h1 : ∑ a ∈ range N with a ≤ b, (1 / 2 : ℝ) ^ Nat.dist a b ≤ 2 := by
    refine hgeo _ (fun a => Nat.dist a b) fun a ha a' ha' h => ?_
    simp only [coe_filter, Set.mem_ofPred_eq] at ha ha'
    simp only [Nat.dist] at h
    omega
  have h2 : ∑ a ∈ range N with ¬a ≤ b, (1 / 2 : ℝ) ^ Nat.dist a b ≤ 1 := by
    have h : ∀ a ∈ (range N).filter (fun a => ¬a ≤ b),
        (1 / 2 : ℝ) ^ Nat.dist a b = 1 / 2 * (1 / 2) ^ (a - b - 1) := by
      intro a ha
      rw [mem_filter] at ha
      have hd : Nat.dist a b = a - b - 1 + 1 := by
        simp only [Nat.dist]
        omega
      rw [hd, pow_succ']
    rw [sum_congr rfl h, ← mul_sum]
    have h3 := hgeo ((range N).filter (fun a => ¬a ≤ b)) (fun a => a - b - 1)
      fun a ha a' ha' h => by
        simp only [coe_filter, Set.mem_ofPred_eq] at ha ha'
        dsimp only at h
        omega
    linarith
  linarith

/-- **The sum over a cube**: `∑_{x ∈ {0,…,N-1}^d} 2^{-∑_i |x_i - y_i|} ≤ 3^d`. -/
theorem sum_cube_half_pow_le {d N : ℕ} (y : Fin d → Fin N) :
    ∑ x : Fin d → Fin N, (1 / 2 : ℝ) ^ (∑ i, Nat.dist (x i) (y i)) ≤ 3 ^ d := by
  have h : ∑ x : Fin d → Fin N, (1 / 2 : ℝ) ^ (∑ i, Nat.dist (x i) (y i))
      = ∏ i, ∑ a : Fin N, (1 / 2 : ℝ) ^ Nat.dist a (y i) := by
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun x _ => (prod_pow_eq_pow_sum _ _ _).symm
  have h3 : (3 : ℝ) ^ d = ∏ _i : Fin d, (3 : ℝ) := by
    rw [prod_const, card_univ, Fintype.card_fin]
  rw [h, h3]
  refine prod_le_prod₀ (fun i _ => sum_nonneg fun a _ => by positivity) fun i _ => ?_
  rw [Fin.sum_univ_eq_sum_range fun a => (1 / 2 : ℝ) ^ Nat.dist a (y i)]
  exact sum_half_pow_dist_le N (y i)

end PhysicsMath.Mathematics
