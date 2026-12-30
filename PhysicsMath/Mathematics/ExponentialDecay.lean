module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The equation `f' = -c f`

## Main results
- `eq_mul_exp_of_hasDerivWithinAt`: on `[0, ∞)` every solution is `f 0 · e^{-cτ}`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Real Set

/-- A function on `[0, ∞)` with `f' = -c f` is an exponential. -/
theorem eq_mul_exp_of_hasDerivWithinAt {f : ℝ → ℝ} {c : ℝ}
    (hf : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt f (-c * f t) (Ici 0) t) {τ : ℝ} (hτ : 0 ≤ τ) :
    f τ = f 0 * exp (-c * τ) := by
  set g : ℝ → ℝ := fun t => f t * exp (c * t) with hg
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt g 0 (Ici 0) t := fun t ht => by
    have h := (hf t ht).mul (((hasDerivAt_id t).const_mul c).exp.hasDerivWithinAt (s := Ici 0))
    refine h.congr_deriv ?_
    simp only [id]
    ring
  have h := constant_of_has_deriv_right_zero (f := g) (a := 0) (b := τ)
    (fun t ht => (hd t ht.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun t ht => (hd t ht.1).mono (Ici_subset_Ici.2 ht.1)) τ (right_mem_Icc.2 hτ)
  simp only [hg, mul_zero, exp_zero, mul_one] at h
  rw [← h, mul_assoc, ← exp_add, neg_mul, add_neg_cancel, exp_zero, mul_one]

end PhysicsMath.Mathematics
