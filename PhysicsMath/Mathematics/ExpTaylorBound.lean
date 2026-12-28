module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Taylor polynomials below the exponential

A Taylor polynomial of odd degree lies below `exp` on the whole line. Pure analysis; no physical
assumption is used.

## Main results
- `sum_range_le_exp_of_even`: `∑_{k<n} x^k/k! ≤ e^x` for even `n` and every real `x`
-/

@[expose] public section

open Real Finset
open scoped Nat

namespace PhysicsMath.Mathematics

private noncomputable def expRemainder (n : ℕ) (x : ℝ) : ℝ :=
  exp x - ∑ k ∈ range n, x ^ k / k !

private theorem hasDerivAt_expRemainder (n : ℕ) (x : ℝ) :
    HasDerivAt (expRemainder (n + 1)) (expRemainder n x) x := by
  refine (hasDerivAt_exp x).sub ?_
  have h : (fun y : ℝ => ∑ k ∈ range (n + 1), y ^ k / k !)
      = fun y : ℝ => (∑ k ∈ range n, y ^ (k + 1) / (k + 1)!) + 1 := by
    funext y
    rw [sum_range_succ']
    simp
  rw [h]
  refine (HasDerivAt.fun_sum fun k _ => ?_).add_const 1
  refine ((hasDerivAt_pow (k + 1) x).div_const _).congr_deriv ?_
  rw [Nat.factorial_succ, Nat.add_sub_cancel]
  push_cast
  field_simp

private theorem expRemainder_zero (n : ℕ) : expRemainder (n + 1) 0 = 0 := by
  simp [expRemainder, sum_range_succ']

private theorem expRemainder_sign (m : ℕ) :
    (∀ x, 0 ≤ expRemainder (2 * m) x) ∧ ∀ x, 0 ≤ x * expRemainder (2 * m + 1) x := by
  have step : ∀ n, (∀ x, 0 ≤ expRemainder n x) → ∀ x, 0 ≤ x * expRemainder (n + 1) x := by
    intro n h x
    have hmono : Monotone (expRemainder (n + 1)) :=
      monotone_of_hasDerivAt_nonneg (fun y => hasDerivAt_expRemainder n y) h
    rcases le_total 0 x with hx | hx
    · exact mul_nonneg hx (expRemainder_zero n ▸ hmono hx)
    · exact mul_nonneg_of_nonpos_of_nonpos hx (expRemainder_zero n ▸ hmono hx)
  induction m with
  | zero =>
    have h0 : ∀ x, 0 ≤ expRemainder 0 x := fun x => by
      simp [expRemainder, (exp_pos x).le]
    exact ⟨h0, step 0 h0⟩
  | succ m ih =>
    have heven : ∀ x, 0 ≤ expRemainder (2 * m + 2) x := by
      intro x
      -- the minimum is at `0`
      have hd : ∀ y, HasDerivAt (expRemainder (2 * m + 2)) (expRemainder (2 * m + 1) y) y :=
        fun y => hasDerivAt_expRemainder _ _
      have hc : Continuous (expRemainder (2 * m + 2)) :=
        continuous_iff_continuousAt.2 fun y => (hd y).continuousAt
      rw [← expRemainder_zero (2 * m + 1)]
      rcases le_total 0 x with hx | hx
      · refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hc.continuousOn
          (fun y _ => (hd y).hasDerivWithinAt) (fun y hy => ?_) Set.self_mem_Ici hx hx
        rw [interior_Ici] at hy
        exact nonneg_of_mul_nonneg_right (ih.2 y) hy
      · refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic 0) hc.continuousOn
          (fun y _ => (hd y).hasDerivWithinAt) (fun y hy => ?_) hx Set.self_mem_Iic hx
        rw [interior_Iic] at hy
        exact nonpos_of_mul_nonneg_right (ih.2 y) hy
    exact ⟨heven, step _ heven⟩

/-- A Taylor polynomial of the exponential with an even number of terms is a lower bound on the
whole line. -/
theorem sum_range_le_exp_of_even {n : ℕ} (hn : Even n) (x : ℝ) :
    ∑ k ∈ range n, x ^ k / k ! ≤ exp x := by
  obtain ⟨m, rfl⟩ := hn
  have := (expRemainder_sign m).1 x
  rw [two_mul] at this
  exact sub_nonneg.1 this

end PhysicsMath.Mathematics
