module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exponential decay from a differential inequality

Pure analysis; no physical assumption is used.

## Main results
- `le_mul_exp_neg_of_hasDerivAt`: `E' ≤ -c E` on `[0, T]` gives `E t ≤ E 0 e^{-ct}`
- `le_mul_exp_neg_of_hasDerivAt_Ioo`: the same if `E` is only continuous at the ends
-/

@[expose] public section

open Set Real

namespace PhysicsMath.Mathematics

/-- A function that is continuous on `[0, T]` and satisfies `E' ≤ -c E` inside decays at least like
`e^{-ct}`. -/
theorem le_mul_exp_neg_of_hasDerivAt_Ioo {E E' : ℝ → ℝ} {c T : ℝ} (hc : ContinuousOn E (Icc 0 T))
    (hE : ∀ t ∈ Ioo 0 T, HasDerivAt E (E' t) t) (h : ∀ t ∈ Ioo 0 T, E' t ≤ -c * E t) {t : ℝ}
    (ht : t ∈ Icc 0 T) : E t ≤ E 0 * exp (-c * t) := by
  have der : ∀ s ∈ Ioo 0 T, HasDerivAt (fun s => E s * exp (c * s))
      ((E' s + c * E s) * exp (c * s)) s := fun s hs => by
    refine ((hE s hs).mul ((hasDerivAt_id' s).const_mul c).exp).congr_deriv ?_
    ring
  have anti : AntitoneOn (fun s => E s * exp (c * s)) (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) (hc.mul (by fun_prop)) ?_ ?_
    · rw [interior_Icc]
      exact fun s hs => (der s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(der s hs).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [h s hs]) (exp_pos _).le
  have h1 := anti (left_mem_Icc.2 (ht.1.trans ht.2)) ht ht.1
  simp only [mul_zero, exp_zero, mul_one] at h1
  rwa [neg_mul, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]

/-- A function with `E' ≤ -c E` on `[0, T]` decays at least like `e^{-ct}`. -/
theorem le_mul_exp_neg_of_hasDerivAt {E E' : ℝ → ℝ} {c T : ℝ}
    (hE : ∀ t ∈ Icc 0 T, HasDerivAt E (E' t) t) (h : ∀ t ∈ Icc 0 T, E' t ≤ -c * E t) {t : ℝ}
    (ht : t ∈ Icc 0 T) : E t ≤ E 0 * exp (-c * t) :=
  le_mul_exp_neg_of_hasDerivAt_Ioo (fun s hs => (hE s hs).continuousAt.continuousWithinAt)
    (fun s hs => hE s (Ioo_subset_Icc_self hs)) (fun s hs => h s (Ioo_subset_Icc_self hs)) ht

end PhysicsMath.Mathematics
