module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.Linarith

/-!
# A positive stationary weight lets every step of a chain be undone

Let `P` be a finite stochastic matrix with a positive stationary weight. If `P i j > 0`, then `i`
can be reached from `j` again by steps of positive probability: no probability can flow one way
only. Hence it suffices to connect the states in either direction to see that the chain is
irreducible. Pure mathematics; no physical assumption is used.

## Main results
- `reflTransGen_reverse_of_stationary`
-/

@[expose] public section

open Finset Relation

namespace PhysicsMath.Mathematics

/-- **Every step can be undone** if there is a positive stationary weight. -/
theorem reflTransGen_reverse_of_stationary {ι : Type*} [Fintype ι] {P : ι → ι → ℝ}
    {w : ι → ℝ} (hP : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1) (hw : ∀ i, 0 < w i)
    (hstat : ∀ j, ∑ i, w i * P i j = w j) {i j : ι} (hij : 0 < P i j) :
    ReflTransGen (fun a b => 0 < P a b) j i := by
  classical
  set C : Finset ι := {k | ReflTransGen (fun a b => 0 < P a b) j k} with hC
  have mem : ∀ k, k ∈ C ↔ ReflTransGen (fun a b => 0 < P a b) j k := fun k => by simp [hC]
  have closed : ∀ k ∈ C, ∑ l ∈ C, P k l = 1 := fun k hk => by
    rw [← hrow k]
    refine sum_subset (subset_univ C) fun l _ hl => ?_
    refine le_antisymm (not_lt.1 fun h => hl ?_) (hP k l)
    exact (mem l).2 (((mem k).1 hk).tail h)
  rw [← mem]
  by_contra hi
  have hsum : ∑ k, w k * ∑ l ∈ C, P k l = ∑ l ∈ C, w l := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun l _ => hstat l
  have hC' : ∑ k ∈ C, w k * ∑ l ∈ C, P k l = ∑ l ∈ C, w l :=
    sum_congr rfl fun k hk => by rw [closed k hk, mul_one]
  have hout : 0 < w i * ∑ l ∈ C, P i l :=
    mul_pos (hw i) (hij.trans_le (single_le_sum (fun l _ => hP i l) ((mem j).2 .refl)))
  have hle : ∑ k ∈ insert i C, w k * ∑ l ∈ C, P k l ≤ ∑ k, w k * ∑ l ∈ C, P k l :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ =>
      mul_nonneg (hw k).le (sum_nonneg fun l _ => hP k l)
  rw [sum_insert hi, hC', hsum] at hle
  linarith

end PhysicsMath.Mathematics
