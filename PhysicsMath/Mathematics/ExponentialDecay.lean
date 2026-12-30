module

public import PhysicsMath.Mathematics.HalfLineODE

/-!
# The equation `f' = -c f`

## Main results
- `eq_mul_exp_neg_of_hasDerivWithinAt`: on `[0, ∞)` every solution is `f 0 · e^{-cτ}`, the case
  of a constant coefficient of `eq_mul_exp_of_hasDerivWithinAt`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Real Set

/-- A function on `[0, ∞)` with `f' = -c f` is an exponential. -/
theorem eq_mul_exp_neg_of_hasDerivWithinAt {f : ℝ → ℝ} {c : ℝ}
    (hf : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt f (-c * f t) (Ici 0) t) {τ : ℝ} (hτ : 0 ≤ τ) :
    f τ = f 0 * exp (-c * τ) := by
  rw [eq_mul_exp_of_hasDerivWithinAt (c := fun _ => -c) continuousOn_const hf hτ,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm τ]

end PhysicsMath.Mathematics
