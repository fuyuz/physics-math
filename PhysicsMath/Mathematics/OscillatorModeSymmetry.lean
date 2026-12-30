module

public import PhysicsMath.Mathematics.LinearOscillator

/-!
# Parity and subtraction formula of the solutions of `y'' + μ y = 0`

`cosMode μ` is even, `sinMode μ` is odd, and `sinMode μ (t - s)` splits into products. Pure
analysis; no physical assumption is used.

## Main results
- `cosMode_neg`, `sinMode_neg`, `sinMode_sub`
-/

@[expose] public section

open Real

namespace PhysicsMath.Mathematics

theorem cosMode_neg (μ t : ℝ) : cosMode μ (-t) = cosMode μ t := by
  unfold cosMode
  split_ifs <;> simp [mul_neg]

theorem sinMode_neg (μ t : ℝ) : sinMode μ (-t) = -sinMode μ t := by
  unfold sinMode
  split_ifs <;> simp [mul_neg, neg_div]

/-- `S(t - s) = S(t) C(s) - C(t) S(s)`. -/
theorem sinMode_sub (μ t s : ℝ) :
    sinMode μ (t - s) = sinMode μ t * cosMode μ s - cosMode μ t * sinMode μ s := by
  have h := eq_cosMode_add_sinMode (μ := μ) (y := fun t => sinMode μ (t - s))
    (v := fun t => cosMode μ (t - s))
    (fun t => (hasDerivAt_sinMode μ (t - s)).comp_sub_const t s)
    (fun t => (hasDerivAt_cosMode μ (t - s)).comp_sub_const t s) t
  rw [h, zero_sub, sinMode_neg, cosMode_neg]
  ring

end PhysicsMath.Mathematics
