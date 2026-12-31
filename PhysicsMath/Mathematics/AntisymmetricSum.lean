module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Basic.Real.Basic

/-!
# The double sum of an antisymmetric function

## Main results
- `sum_sum_antisymm`, `sum_sum_antisymm_finset`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Finset

/-- The double sum of an antisymmetric function over a finite set vanishes. -/
theorem sum_sum_antisymm_finset {ι M : Type*} (𝕜 : Type*) [DivisionRing 𝕜] [CharZero 𝕜]
    [AddCommGroup M] [Module 𝕜 M] (F : ι → ι → M) (h : ∀ i j, F j i = -F i j) (s : Finset ι) :
    ∑ i ∈ s, ∑ j ∈ s, F i j = 0 := by
  have h1 : ∑ i ∈ s, ∑ j ∈ s, F i j = -∑ i ∈ s, ∑ j ∈ s, F i j := by
    conv_lhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => h i j
  have h2 : (2 : 𝕜) • ∑ i ∈ s, ∑ j ∈ s, F i j = 0 := by
    rw [two_smul]
    nth_rw 2 [h1]
    exact add_neg_cancel _
  have h3 : ((2 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero 1)
  rw [Nat.cast_ofNat] at h3
  exact (smul_eq_zero.1 h2).resolve_left h3

/-- The double sum of an antisymmetric function vanishes. -/
theorem sum_sum_antisymm {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M] (F : ι → ι → M)
    (h : ∀ i j, F j i = -F i j) : ∑ i, ∑ j, F i j = 0 :=
  sum_sum_antisymm_finset ℝ F h univ

end PhysicsMath.Mathematics
