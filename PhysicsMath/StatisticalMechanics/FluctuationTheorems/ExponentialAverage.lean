module

public import Mathlib.Analysis.Complex.Exponential
public import PhysicsMath.StatisticalMechanics.FluctuationTheorems.Basic

/-!
# Consequences of a bound on an exponential average

All fluctuation theorems have the form `⟨exp (-Y)⟩ = 1`, or `≤ 1`, for a quantity `Y` such as the
dissipated work in units of `1/β`, or the entropy production. This file derives what such a relation
says about `Y`. It contains no physical assumption.

## Main results
- `expect_nonneg_of_expect_exp_neg_le_one`: `⟨Y⟩ ≥ 0` (a form of Jensen's inequality)
- `expect_eq_zero_iff`: if `⟨exp (-Y)⟩ ≤ 1`, then `⟨Y⟩ = 0` exactly if `Y = 0` whenever it has
  nonzero probability
- `prob_le_exp_neg`: `P (Y ≤ -z) ≤ exp (-z)`
-/

@[expose] public section

open Real

namespace PhysicsMath.StatisticalMechanics.FluctuationTheorems

open Canonical

variable {α : Type*} [Fintype α] {P Y : α → ℝ}

private theorem sum_mul_gap (hP : IsDistribution P) :
    ∑ x, P x * (exp (-Y x) - (-Y x + 1)) = expect P (fun x => exp (-Y x)) + expect P Y - 1 := by
  have h : ∀ x, P x * (exp (-Y x) - (-Y x + 1)) = P x * exp (-Y x) + P x * Y x - P x :=
    fun x => by ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, hP.sum_eq_one, expect]

private theorem mul_gap_nonneg (hP : IsDistribution P) (x : α) :
    0 ≤ P x * (exp (-Y x) - (-Y x + 1)) :=
  mul_nonneg (hP.nonneg x) (sub_nonneg.mpr (add_one_le_exp _))

/-- If `⟨exp (-Y)⟩ ≤ 1`, then `⟨Y⟩ ≥ 0`. -/
theorem expect_nonneg_of_expect_exp_neg_le_one (hP : IsDistribution P)
    (h : expect P (fun x => exp (-Y x)) ≤ 1) : 0 ≤ expect P Y := by
  have h₀ : 0 ≤ ∑ x, P x * (exp (-Y x) - (-Y x + 1)) :=
    Finset.sum_nonneg fun x _ => mul_gap_nonneg hP x
  rw [sum_mul_gap hP] at h₀
  linarith

/-- If `⟨exp (-Y)⟩ ≤ 1`, the mean of `Y` vanishes exactly if `Y` vanishes on every outcome of
nonzero probability. -/
theorem expect_eq_zero_iff (hP : IsDistribution P) (h : expect P (fun x => exp (-Y x)) ≤ 1) :
    expect P Y = 0 ↔ ∀ x, P x ≠ 0 → Y x = 0 := by
  constructor
  · intro h₀ x hx
    have hsum : ∑ x, P x * (exp (-Y x) - (-Y x + 1)) = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg fun x _ => mul_gap_nonneg hP x)
      rw [sum_mul_gap hP, h₀]
      linarith
    have hx₀ := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => mul_gap_nonneg hP x).mp hsum x
      (Finset.mem_univ x)
    have hgap := (mul_eq_zero.mp hx₀).resolve_left hx
    by_contra hY
    have := add_one_lt_exp (neg_ne_zero.mpr hY)
    linarith
  · intro h₀
    refine Finset.sum_eq_zero fun x _ => ?_
    rcases eq_or_ne (P x) 0 with hx | hx
    · rw [hx, zero_mul]
    · rw [h₀ x hx, mul_zero]

/-- If `⟨exp (-Y)⟩ ≤ 1`, the probability of `Y ≤ -z` is at most `exp (-z)`. -/
theorem prob_le_exp_neg (hP : IsDistribution P) (h : expect P (fun x => exp (-Y x)) ≤ 1) (z : ℝ) :
    prob P (fun x => Y x ≤ -z) ≤ exp (-z) := by
  have h₁ : prob P (fun x => Y x ≤ -z) * exp z ≤ 1 := by
    refine le_trans ?_ h
    rw [prob, Finset.sum_mul, expect]
    refine (Finset.sum_le_sum fun x hx => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun x _ _ => mul_nonneg (hP.nonneg x) (exp_pos _).le)
    have hY := (Finset.mem_filter.mp hx).2
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (hP.nonneg x)
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]
  exact h₁

end PhysicsMath.StatisticalMechanics.FluctuationTheorems
