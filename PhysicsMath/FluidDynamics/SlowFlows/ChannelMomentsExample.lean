module

public import PhysicsMath.FluidDynamics.SlowFlows.ChannelMoments

/-!
# An explicit solution of the equations of the moments

For a substance released uniformly over the cross section of the channel, the moments are
polynomials. So the equations of `IsChannelMoments` have solutions.

## Physical assumptions
Those of `ChannelMoments.lean`.

## Main results
- `isChannelMoments_uniform`

## References
- R. Aris, *On the dispersion of a solute in a fluid flowing through a tube*, Proc. R. Soc. A
  **235**, 67 (1956)
-/

@[expose] public section

open MeasureTheory Set Real Filter intervalIntegral PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.FluidDynamics.SlowFlows

variable {D U h : ℝ}

/-! ### An explicit solution -/

/-- The stationary part of `m₂`. -/
private noncomputable def channelProfile₂ (D U h y : ℝ) : ℝ :=
  2 * U ^ 2 * h ^ 4 / D ^ 2 * ((1 / 105) * (y / h) ^ 2 + (1 / 4) * (-(7 / 120) * (y / h) ^ 2
    + 17 / 240 * (y / h) ^ 4 - 7 / 120 * (y / h) ^ 6 + 3 / 224 * (y / h) ^ 8))

private theorem hasDerivAt_channelProfile₂ (hh : h ≠ 0) (y : ℝ) :
    HasDerivAt (channelProfile₂ D U h)
      (2 * U ^ 2 * h ^ 3 / D ^ 2 * ((2 / 105) * (y / h) + (1 / 4) * (-(7 / 60) * (y / h)
        + 17 / 60 * (y / h) ^ 3 - 7 / 20 * (y / h) ^ 5 + 3 / 28 * (y / h) ^ 7))) y := by
  have d := (hasDerivAt_id' y).div_const h
  refine ((((d.fun_pow 2).const_mul (1 / 105)).add
    (((((d.fun_pow 2).const_mul (-(7 / 120))).add ((d.fun_pow 4).const_mul (17 / 240))).sub
      ((d.fun_pow 6).const_mul (7 / 120))).add ((d.fun_pow 8).const_mul (3 / 224))
        |>.const_mul (1 / 4))).const_mul (2 * U ^ 2 * h ^ 4 / D ^ 2)).congr_deriv ?_
  push_cast
  field_simp
  ring

private theorem deriv_deriv_channelProfile₂ (hh : h ≠ 0) (hD : D ≠ 0) (y : ℝ) :
    D * deriv (deriv (channelProfile₂ D U h)) y = 2 * (taylorDiffusivity D U h - D)
      - 2 * (channelVelocity U h y - U) * channelProfile D U h y := by
  have d := (hasDerivAt_id' y).div_const h
  have d2 := ((d.const_mul (2 / 105)).fun_add
    ((((d.const_mul (-(7 / 60))).fun_add ((d.fun_pow 3).const_mul (17 / 60))).fun_sub
      ((d.fun_pow 5).const_mul (7 / 20))).fun_add ((d.fun_pow 7).const_mul (3 / 28))
        |>.const_mul (1 / 4))).const_mul (2 * U ^ 2 * h ^ 3 / D ^ 2)
  have e : deriv (channelProfile₂ D U h) = fun y => 2 * U ^ 2 * h ^ 3 / D ^ 2
      * ((2 / 105) * (y / h) + (1 / 4) * (-(7 / 60) * (y / h)
        + 17 / 60 * (y / h) ^ 3 - 7 / 20 * (y / h) ^ 5 + 3 / 28 * (y / h) ^ 7)) :=
    funext fun y => (hasDerivAt_channelProfile₂ hh y).deriv
  rw [e, d2.deriv, taylorDiffusivity_sub hD, channelVelocity, channelProfile]
  push_cast
  field_simp
  ring

/-- **The equations of the moments have solutions**: for a substance released uniformly over the
cross section, `m₀ = 1`, with `m₁` and `m₂` given by polynomials. -/
theorem isChannelMoments_uniform (hD : D ≠ 0) (hh : h ≠ 0) (U : ℝ) :
    ∃ m₁ m₂, IsChannelMoments D U h (fun _ _ => 1) m₁ m₂ := by
  have p1 : ∀ t : ℝ, deriv (fun y => U * t + channelProfile D U h y)
      = deriv (channelProfile D U h) := fun t =>
    funext fun y => deriv_const_add (U * t)
  have c2 : ∀ n : ℕ∞, ContDiff ℝ n (channelProfile₂ D U h) := fun n => by
    have d : ContDiff ℝ n fun y : ℝ => y / h := contDiff_id.div_const h
    exact contDiff_const.mul ((contDiff_const.mul (d.pow 2)).add (contDiff_const.mul
      ((((contDiff_const.mul (d.pow 2)).add (contDiff_const.mul (d.pow 4))).sub
        (contDiff_const.mul (d.pow 6))).add (contDiff_const.mul (d.pow 8)))))
  set m₂ : ℝ → ℝ → ℝ := fun t y => (U * t) ^ 2 + 2 * U * t * channelProfile D U h y
    + 2 * taylorDiffusivity D U h * t + channelProfile₂ D U h y with hm₂
  have dy : ∀ t, deriv (m₂ t)
      = fun y => 2 * U * t * deriv (channelProfile D U h) y + deriv (channelProfile₂ D U h) y := by
    intro t
    funext y
    exact ((((((contDiff_channelProfile (n := 1)).differentiable one_ne_zero y).hasDerivAt.const_mul
      (2 * U * t)).const_add ((U * t) ^ 2)).add_const (2 * taylorDiffusivity D U h * t)).add
      ((c2 1).differentiable one_ne_zero y).hasDerivAt).deriv
  have dt : ∀ t y, deriv (fun r => m₂ r y) t
      = 2 * (U * t) * U + 2 * U * channelProfile D U h y + 2 * taylorDiffusivity D U h := by
    intro t y
    have u := (hasDerivAt_id' t).const_mul U
    refine (((((u.fun_pow 2).add (((hasDerivAt_id' t).const_mul (2 * U)).mul_const
      (channelProfile D U h y))).add ((hasDerivAt_id' t).const_mul
      (2 * taylorDiffusivity D U h))).add_const (channelProfile₂ D U h y)).congr_deriv ?_).deriv
    push_cast
    ring
  have walls : deriv (channelProfile D U h) (-h) = 0 ∧ deriv (channelProfile D U h) h = 0 ∧
      deriv (channelProfile₂ D U h) (-h) = 0 ∧ deriv (channelProfile₂ D U h) h = 0 := by
    simp only [deriv_channelProfile hh, (hasDerivAt_channelProfile₂ hh _).deriv,
      neg_div, div_self hh]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  refine ⟨fun t y => U * t + channelProfile D U h y, m₂, contDiff_const,
    (contDiff_const.mul contDiff_fst).add (contDiff_channelProfile.comp contDiff_snd), ?_,
    fun t _ y _ => by simp, fun t _ y _ => ?_, fun t _ y _ => ?_, fun t _ => by simp,
    fun t _ => ?_, fun t _ => ?_⟩
  · have p : ContDiff ℝ 2 fun q : ℝ × ℝ => channelProfile D U h q.2 :=
      contDiff_channelProfile.comp contDiff_snd
    exact ((((contDiff_const.mul contDiff_fst).pow 2).add
      ((contDiff_const.mul contDiff_fst).mul p)).add (contDiff_const.mul contDiff_fst)).add
      ((c2 2).comp contDiff_snd)
  · have d : deriv (fun r => U * r + channelProfile D U h y) t = U := by
      exact ((((hasDerivAt_id' t).const_mul U).add_const (channelProfile D U h y)).congr_deriv
        (mul_one U)).deriv
    rw [d, p1, deriv_deriv_channelProfile hh hD]
    ring
  · have dd : deriv (deriv (m₂ t)) y
        = 2 * U * t * deriv (deriv (channelProfile D U h)) y
          + deriv (deriv (channelProfile₂ D U h)) y := by
      rw [dy]
      exact (((((contDiff_channelProfile (n := 2)).deriv' (n := 1)).differentiable
        one_ne_zero y).hasDerivAt.const_mul (2 * U * t)).add
        (((c2 2).deriv' (n := 1)).differentiable one_ne_zero y).hasDerivAt).deriv
    rw [dt, dd]
    linear_combination (-(2 * U * t)) * deriv_deriv_channelProfile (D := D) (U := U) hh hD y
      - deriv_deriv_channelProfile₂ (U := U) hh hD y
  · simp only [p1]
    exact ⟨walls.1, walls.2.1⟩
  · simp only [dy, walls.1, walls.2.1, walls.2.2.1, walls.2.2.2, mul_zero, add_zero, and_self]

end PhysicsMath.FluidDynamics.SlowFlows
