module

public import PhysicsMath.StatisticalMechanics.EscapeRates.Kramers

/-!
# Escape out of one well of a double well

In the potential `U = x⁴/4 - x²/2` a particle goes from the minimum `-1` over the barrier at `0`
to the other minimum `1`, with a reflecting wall at any `a < -1`. Kramers' formula gives
`τ(-1) ~ √2 π γ e^{1/(4T)}`.

## Physical assumptions
Those of `Kramers.lean`. The potential is an input.

## Main results
- `isEquivalent_meanPassageTime_doubleWell`

## References
- H. A. Kramers, *Brownian motion in a field of force and the diffusion model of chemical
  reactions*, Physica **7**, 284 (1940)
-/

@[expose] public section

open Filter Asymptotics
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.EscapeRates

/-- The double well `U = x⁴/4 - x²/2`. -/
noncomputable def doubleWell (x : ℝ) : ℝ := x ^ 4 / 4 - x ^ 2 / 2

theorem contDiff_doubleWell : ContDiff ℝ 2 doubleWell :=
  ((contDiff_id.pow 4).div_const 4).sub ((contDiff_id.pow 2).div_const 2)

/-- The curvature of the double well is `3x² - 1`. -/
theorem deriv_deriv_doubleWell (x : ℝ) : deriv (deriv doubleWell) x = 3 * x ^ 2 - 1 := by
  have h1 : deriv doubleWell = fun x => x ^ 3 - x := by
    funext y
    refine (((hasDerivAt_pow 4 y).div_const 4).sub
      ((hasDerivAt_pow 2 y).div_const 2) |>.congr_deriv ?_).deriv
    push_cast
    ring
  rw [h1]
  refine (((hasDerivAt_pow 3 x).sub (hasDerivAt_id x)).congr_deriv ?_).deriv
  push_cast
  ring

/-- **The escape out of the left well**: `τ(-1) ~ √2 π γ e^{1/(4T)}` as `T → 0⁺`. -/
theorem isEquivalent_meanPassageTime_doubleWell (γ : ℝ) {a : ℝ} (ha : a < -1) :
    (fun T => meanPassageTime γ T doubleWell a 1 (-1)) ~[𝓝[>] 0]
      fun T => √2 * Real.pi * γ * Real.exp (1 / (4 * T)) := by
  have h := isEquivalent_meanPassageTime γ (b := 1) (xm := -1) (xM := 0) contDiff_doubleWell ha
    (by norm_num) one_pos (by rw [deriv_deriv_doubleWell]; norm_num)
    (by rw [deriv_deriv_doubleWell]; norm_num) fun y z _ hzy hy1 hy hne => ?_
  · refine h.congr_right (Eventually.of_forall fun T => ?_)
    have h1 : deriv (deriv doubleWell) (-1) * |deriv (deriv doubleWell) 0| = 2 := by
      rw [deriv_deriv_doubleWell, deriv_deriv_doubleWell]
      norm_num
    have h2 : doubleWell 0 - doubleWell (-1) = 1 / 4 := by
      unfold doubleWell
      norm_num
    have h3 : 2 * Real.pi * γ / √2 = √2 * Real.pi * γ := by
      rw [div_eq_iff (by positivity)]
      have h4 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
      linear_combination -(Real.pi * γ) * h4
    rw [kramersTime, h1, h2, h3, div_div]
  -- the barrier from the left minimum to the top is the only highest one
  have hU : ∀ x, doubleWell x = (x ^ 2 - 1) ^ 2 / 4 - 1 / 4 := fun x => by
    unfold doubleWell
    ring
  have hy2 : y ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_le]
    exact ⟨hy, hy1⟩
  have htop : doubleWell 0 - doubleWell (-1) = 1 / 4 := by
    unfold doubleWell
    norm_num
  have hUy : doubleWell y = -(y ^ 2 * (2 - y ^ 2) / 4) := by
    unfold doubleWell
    ring
  have hUy0 : 0 ≤ y ^ 2 * (2 - y ^ 2) / 4 :=
    div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)
  have hUz : 0 ≤ (z ^ 2 - 1) ^ 2 / 4 := by positivity
  rw [htop, hUy, hU z]
  refine lt_of_le_of_ne (by linarith) fun heq => hne ?_
  have hy0 : y ^ 2 * (2 - y ^ 2) / 4 = 0 := by linarith
  have hz0 : (z ^ 2 - 1) ^ 2 / 4 = 0 := by linarith
  have hy' : y = 0 := by
    rcases mul_eq_zero.1 ((div_eq_zero_iff.1 hy0).resolve_right (by norm_num)) with h | h
    · exact pow_eq_zero_iff two_ne_zero |>.1 h
    · linarith
  have hz' : z = -1 := by
    have h1 := (div_eq_zero_iff.1 hz0).resolve_right (by norm_num)
    have h2 : z ^ 2 = 1 ^ 2 := by
      have := pow_eq_zero_iff two_ne_zero |>.1 h1
      linear_combination this
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
    · linarith
    · exact h
  rw [hy', hz']

end PhysicsMath.StatisticalMechanics.EscapeRates
