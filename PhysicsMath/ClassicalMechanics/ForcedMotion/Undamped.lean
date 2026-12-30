module

public import PhysicsMath.ClassicalMechanics.ForcedMotion.Resonance

/-!
# The driven oscillator without friction: growth and beats

`x'' + ω₀² x = f cos ωt`, started at rest.

## Physical assumptions
Those of `Oscillator.lean` with no friction, `γ = 0`, which is an idealization: with any friction
the amplitude stays finite (`Resonance.lean`).

## Main results
- `position_eq_resonant`: at `ω = ω₀` the motion is `(f t/(2ω₀)) sin ω₀t`: the amplitude grows
  linearly, and the motion is unbounded (`not_bounded_resonant`)
- `position_eq_beats`: for `ω² ≠ ω₀²` it is
  `(2f/(ω₀² - ω²)) sin((ω₀ - ω)t/2) sin((ω₀ + ω)t/2)`: a fast oscillation inside a slow one

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §22
-/

@[expose] public section

open Real PhysicsMath.Mathematics

namespace PhysicsMath.ClassicalMechanics.ForcedMotion

variable {ω₀ ω f : ℝ} {x v : ℝ → ℝ}

private theorem hasDerivAt_cos_const (ω t : ℝ) :
    HasDerivAt (fun s => cos (ω * s)) (-(sin (ω * t)) * ω) t := by
  simpa using ((hasDerivAt_id' t).const_mul ω).cos

private theorem hasDerivAt_sin_const (ω t : ℝ) :
    HasDerivAt (fun s => sin (ω * s)) (cos (ω * t) * ω) t := by
  simpa using ((hasDerivAt_id' t).const_mul ω).sin

/-- **Resonance without friction**: started at rest and driven with its own frequency, the
oscillator moves as `(f t/(2ω₀)) sin ω₀t`. -/
theorem position_eq_resonant (hω₀ : ω₀ ≠ 0)
    (h : IsOscillatorMotion 0 ω₀ (cosineDrive f ω₀) x v) (hx : x 0 = 0) (hv : v 0 = 0) :
    x = fun t => f * t / (2 * ω₀) * sin (ω₀ * t) := by
  have hr : IsOscillatorMotion 0 ω₀ (cosineDrive f ω₀) (fun t => f * t / (2 * ω₀) * sin (ω₀ * t))
      (fun t => f / (2 * ω₀) * (sin (ω₀ * t) + ω₀ * t * cos (ω₀ * t))) := by
    have e : (fun t => f * t / (2 * ω₀) * sin (ω₀ * t))
        = fun t => f / (2 * ω₀) * (t * sin (ω₀ * t)) := funext fun t => by ring
    rw [e]
    refine ⟨fun t => ?_, fun t => ?_⟩
    · refine (((hasDerivAt_id' t).mul (hasDerivAt_sin_const ω₀ t)).const_mul
        (f / (2 * ω₀))).congr_deriv ?_
      ring
    · refine (((hasDerivAt_sin_const ω₀ t).add (((hasDerivAt_id' t).const_mul ω₀).mul
        (hasDerivAt_cos_const ω₀ t))).const_mul (f / (2 * ω₀))).congr_deriv ?_
      simp only [cosineDrive]
      field_simp
      ring
  exact h.position_unique hr (by simp [hx]) (by simp [hv])

/-- The resonant motion is not bounded. -/
theorem not_bounded_resonant (hω₀ : 0 < ω₀) (hf : f ≠ 0) (C : ℝ) :
    ∃ t, C < |f * t / (2 * ω₀) * sin (ω₀ * t)| := by
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (|f| / (2 * ω₀) * (π / 2 / ω₀)))
  have hf' : 0 < |f| := abs_pos.2 hf
  have hc : 0 < |f| / (2 * ω₀) * (π / 2 / ω₀) := by positivity
  rw [div_lt_iff₀ hc] at hn
  refine ⟨(π / 2 + n * (2 * π)) / ω₀, hn.trans_le ?_⟩
  have hs : sin (ω₀ * ((π / 2 + n * (2 * π)) / ω₀)) = 1 := by
    rw [mul_div_cancel₀ _ hω₀.ne', sin_add_nat_mul_two_pi, sin_pi_div_two]
  have ht : (n : ℝ) * (π / 2 / ω₀) ≤ (π / 2 + n * (2 * π)) / ω₀ := by
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hω₀.le
    have h1 : (n : ℝ) * (π / 2) ≤ n * (2 * π) :=
      mul_le_mul_of_nonneg_left (by linarith [pi_pos]) n.cast_nonneg
    linarith [pi_pos]
  have ht0 : 0 ≤ (π / 2 + n * (2 * π)) / ω₀ := by positivity
  rw [hs, mul_one, abs_div, abs_mul, abs_of_nonneg ht0, abs_of_pos (by positivity : 0 < 2 * ω₀),
    mul_div_right_comm, mul_left_comm]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

/-- **Beats**: started at rest and driven off resonance, the oscillator moves as
`(2f/(ω₀² - ω²)) sin((ω₀ - ω)t/2) sin((ω₀ + ω)t/2)`. -/
theorem position_eq_beats (hω : ω ^ 2 ≠ ω₀ ^ 2)
    (h : IsOscillatorMotion 0 ω₀ (cosineDrive f ω) x v) (hx : x 0 = 0) (hv : v 0 = 0) :
    x = fun t => 2 * f / (ω₀ ^ 2 - ω ^ 2) * sin ((ω₀ - ω) * t / 2) * sin ((ω₀ + ω) * t / 2) := by
  have hd : ω₀ ^ 2 - ω ^ 2 ≠ 0 := sub_ne_zero.2 hω.symm
  have e : (fun t => 2 * f / (ω₀ ^ 2 - ω ^ 2) * sin ((ω₀ - ω) * t / 2)
      * sin ((ω₀ + ω) * t / 2))
      = fun t => f / (ω₀ ^ 2 - ω ^ 2) * (cos (ω * t) - cos (ω₀ * t)) := funext fun t => by
    have h1 : (ω * t + ω₀ * t) / 2 = (ω₀ + ω) * t / 2 := by ring
    have h2 : (ω * t - ω₀ * t) / 2 = -((ω₀ - ω) * t / 2) := by ring
    rw [cos_sub_cos, h1, h2, sin_neg]
    ring
  rw [e]
  have hr : IsOscillatorMotion 0 ω₀ (cosineDrive f ω)
      (fun t => f / (ω₀ ^ 2 - ω ^ 2) * (cos (ω * t) - cos (ω₀ * t)))
      (fun t => f / (ω₀ ^ 2 - ω ^ 2) * (-(sin (ω * t)) * ω - -(sin (ω₀ * t)) * ω₀)) := by
    refine ⟨fun t => ((hasDerivAt_cos_const ω t).sub (hasDerivAt_cos_const ω₀ t)).const_mul _,
      fun t => ?_⟩
    refine ((((hasDerivAt_sin_const ω t).neg.mul_const ω).sub
      ((hasDerivAt_sin_const ω₀ t).neg.mul_const ω₀)).const_mul _).congr_deriv ?_
    simp only [cosineDrive]
    field_simp
    ring
  exact h.position_unique hr (by simp [hx]) (by simp [hv])

end PhysicsMath.ClassicalMechanics.ForcedMotion
