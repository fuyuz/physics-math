module

public import PhysicsMath.Relativity.Special.ProperTime

/-!
# The twin paradox

One twin moves uniformly from the event `x` to the event `z`. The other also goes from `x` to `z`,
but in two uniform legs, turning around at the event `y`. The second twin is younger on return.
There is no paradox: only the first twin stays in a single inertial frame.

## Idealization
The turn-around is instantaneous, and the time shown by the travelling clock is read as the sum of
the proper times of the two legs (see "Reading results about clocks" in `Postulates.lean`).

## Main results
- `properTime_add_le`: the broken worldline takes no more proper time than the straight one
- `twin_paradox`: it takes strictly less if the worldline really has a kink
- `twin_paradox_round_trip`: a round trip at speed `w` ages the traveller by `√(1 - w²/c²)` times
  the time that passes at home

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §3
-/

@[expose] public section

namespace PhysicsMath.Relativity.Special

open PhysicsMath.SpaceTime.Minkowski

/-- A uniformly moving clock that goes from `x` to `z` shows at least as much time as the two legs
through `y` together, if both legs are timelike and future-directed. -/
theorem properTime_add_le {c : ℝ} (hc : 0 < c) {x y z : FourVector}
    (h₁ : IsTimelike (y - x)) (h₂ : IsTimelike (z - y))
    (f₁ : IsFutureDirected (y - x)) (f₂ : IsFutureDirected (z - y)) :
    properTime c x y + properTime c y z ≤ properTime c x z := by
  have h := sqrt_add_sqrt_le h₁ h₂ f₁ f₂
  rw [add_comm (y - x), sub_add_sub_cancel] at h
  rw [properTime, properTime, properTime, ← add_div]
  exact div_le_div_of_nonneg_right h hc.le

/-- **Twin paradox**: if the travelling twin changes velocity at `y` (the two legs are not
parallel), then strictly less time passes for the traveller than for the twin who moves uniformly
from `x` to `z`. -/
theorem twin_paradox {c : ℝ} (hc : 0 < c) {x y z : FourVector}
    (h₁ : IsTimelike (y - x)) (h₂ : IsTimelike (z - y))
    (f₁ : IsFutureDirected (y - x)) (f₂ : IsFutureDirected (z - y))
    (turns : ∀ r : ℝ, z - y ≠ r • (y - x)) :
    properTime c x y + properTime c y z < properTime c x z := by
  have h := sqrt_add_sqrt_lt h₁ h₂ f₁ f₂ turns
  rw [add_comm (y - x), sub_add_sub_cancel] at h
  rw [properTime, properTime, properTime, ← add_div]
  exact div_lt_div_of_pos_right h hc

/-- **The round trip**. The traveller leaves with velocity `w` along the first axis for the
coordinate time `T` and returns with velocity `-w` for the time `T`. The twin at home ages `2T`,
the traveller `2T √(1 - w²/c²)`. For `|w| > c` the first equation reads `0 = 0` and means
nothing. -/
theorem twin_paradox_round_trip {c T w : ℝ} (hc : 0 < c) (hT : 0 ≤ T) (x : FourVector) :
    let turn := x + T • ![c, w, 0, 0]
    let back := turn + T • ![c, -w, 0, 0]
    properTime c x turn + properTime c turn back = 2 * T * √(1 - w ^ 2 / c ^ 2) ∧
      properTime c x back = 2 * T := by
  intro turn back
  constructor
  · simp only [turn, back, properTime_uniform hc hT, neg_sq]
    ring_nf
  · have h : back = x + (2 * T) • ![c, 0, 0, 0] := by
      funext μ
      fin_cases μ <;> simp [turn, back, Matrix.vecHead, Matrix.vecTail]
      ring
    rw [h, properTime_uniform hc (by positivity)]
    simp

end PhysicsMath.Relativity.Special
