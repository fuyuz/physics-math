module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exponential decay from a differential inequality

Pure analysis; no physical assumption is used.

## Main results
- `le_mul_exp_neg_of_hasDerivAt`: `E' ≤ -c E` on `[0, T]` gives `E t ≤ E 0 e^{-ct}`
-/

@[expose] public section

open Set Real

namespace PhysicsMath.Mathematics

/-- A function with `E' ≤ -c E` on `[0, T]` decays at least like `e^{-ct}`. -/
theorem le_mul_exp_neg_of_hasDerivAt {E E' : ℝ → ℝ} {c T : ℝ}
    (hE : ∀ t ∈ Icc 0 T, HasDerivAt E (E' t) t) (h : ∀ t ∈ Icc 0 T, E' t ≤ -c * E t) {t : ℝ}
    (ht : t ∈ Icc 0 T) : E t ≤ E 0 * exp (-c * t) := by
  have der : ∀ s ∈ Icc 0 T, HasDerivAt (fun s => E s * exp (c * s))
      ((E' s + c * E s) * exp (c * s)) s := fun s hs => by
    refine ((hE s hs).mul ((hasDerivAt_id' s).const_mul c).exp).congr_deriv ?_
    ring
  have anti : AntitoneOn (fun s => E s * exp (c * s)) (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun s hs => (der s hs).continuousAt.continuousWithinAt)
      (fun s hs => (der s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs => ?_
    rw [(der s (interior_subset hs)).deriv]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (exp_pos _).le
    linarith [h s (interior_subset hs)]
  have h1 := anti (left_mem_Icc.2 (ht.1.trans ht.2)) ht ht.1
  simp only [mul_zero, exp_zero, mul_one] at h1
  rwa [neg_mul, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]

end PhysicsMath.Mathematics
