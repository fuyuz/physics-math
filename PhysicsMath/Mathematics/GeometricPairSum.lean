module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Data.Nat.Dist
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# The sum of `q^{|i-j|}` over all pairs

`∑_{i,j<N} q^{|i-j|} = N (1+q)/(1-q) - 2q (1-q^N)/(1-q)²`. Pure mathematics; no physical
assumption is used.

## Main results
- `sum_sum_pow_dist`
-/

@[expose] public section

open Finset

namespace PhysicsMath.Mathematics

variable {𝕜 : Type*} [Field 𝕜]

/-- The sum of `q^{|i-j|}` over all pairs of indices below `N`. -/
theorem sum_sum_pow_dist {q : 𝕜} (hq : q ≠ 1) (N : ℕ) :
    ∑ i : Fin N, ∑ j : Fin N, q ^ Nat.dist i j
      = N * (1 + q) / (1 - q) - 2 * q * (1 - q ^ N) / (1 - q) ^ 2 := by
  have h1 : 1 - q ≠ 0 := sub_ne_zero.2 hq.symm
  have hgeom : ∀ n : ℕ, (1 - q) * ∑ k : Fin n, q ^ Nat.dist k n = q * (1 - q ^ n) := by
    intro n
    have h : ∑ k : Fin n, q ^ Nat.dist k n = q * ∑ k ∈ range n, q ^ k := by
      rw [Fin.sum_univ_eq_sum_range fun k => q ^ Nat.dist k n, mul_sum,
        ← sum_range_reflect (fun k => q * q ^ k)]
      refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      rw [← pow_succ', Nat.dist_eq_sub_of_le hk.le]
      congr 1
      lia
    rw [h, mul_left_comm, mul_neg_geom_sum]
  have key : (1 - q) ^ 2 * ∑ i : Fin N, ∑ j : Fin N, q ^ Nat.dist i j
      = N * ((1 + q) * (1 - q)) - 2 * q * (1 - q ^ N) := by
    induction N with
    | zero => simp
    | succ n ih =>
      have hstep : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), q ^ Nat.dist i j
          = ∑ i : Fin n, ∑ j : Fin n, q ^ Nat.dist i j
            + 2 * ∑ k : Fin n, q ^ Nat.dist k n + 1 := by
        simp only [Fin.sum_univ_castSucc, sum_add_distrib, Fin.val_castSucc, Fin.val_last,
          Nat.dist_self, pow_zero, Nat.dist_comm n]
        ring
      rw [hstep]
      push_cast
      linear_combination ih + 2 * (1 - q) * hgeom n
  field_simp
  linear_combination key

end PhysicsMath.Mathematics
