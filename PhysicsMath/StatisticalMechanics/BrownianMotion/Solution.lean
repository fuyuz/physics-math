module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import PhysicsMath.Mathematics.DampedIntegralEquation
public import PhysicsMath.Mathematics.WienerIntegral
public import PhysicsMath.StatisticalMechanics.BrownianMotion.Postulates

/-!
# Solution of the Langevin equation

With `κ = γ/m`, the Langevin equation has exactly one solution for each path `w` of the random
force,
`v(t) = e^{-κt} v(0) + (σ/m) (w(t) - κ ∫₀ᵗ e^{-κ(t-s)} w(s) ds) + (1/m) ∫₀ᵗ e^{-κ(t-s)} F(s) ds`.
The second term is what one writes as `(σ/m) ∫₀ᵗ e^{-κ(t-s)} dW(s)`. It is Gaussian, with mean `0`,
and independent of the initial data.

## Physical assumptions
The Langevin equation (`Postulates.lean`).

## Main definitions
- `velocity`, `position`: the solution
- `noiseIntegral`: `∫₀ᵗ e^{-κ(t-s)} dw(s)`
- `Ensemble.velocity`, `Ensemble.position`: the random motion

## Main results
- `isLangevinMotion_velocity`: existence
- `IsLangevinMotion.velocity_eq`, `IsLangevinMotion.position_eq`: uniqueness
- `velocity_eq_add`: the explicit formula
- `Ensemble.hasLaw_noiseIntegral`: the random part has the variance `(1 - e^{-2κt}) / (2κ)`
- `Ensemble.hasLaw_velocity_of_const`: for a given initial velocity, `v(t)` is Gaussian with mean
  `e^{-κt} v(0)` and variance `σ²/(2γm) (1 - e^{-2κt})`

## References
- G. E. Uhlenbeck, L. S. Ornstein, *On the theory of the Brownian motion*, Phys. Rev. **36**,
  823 (1930)
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory Set intervalIntegral PhysicsMath.Mathematics
open scoped NNReal

namespace PhysicsMath.StatisticalMechanics.BrownianMotion

namespace Particle

variable (S : Particle)

/-- The relaxation rate `κ = γ/m` of the velocity. -/
noncomputable def rate : ℝ :=
  S.friction / S.mass

theorem rate_pos : 0 < S.rate :=
  div_pos S.friction_pos S.mass_pos

end Particle

variable (S : Particle) {F w x v : ℝ → ℝ} {v₀ x₀ t κ : ℝ}

/-- The momentum per mass that the particle would have without friction,
`v(0) + (σ w(t) + ∫₀ᵗ F) / m`. -/
noncomputable def drive (F : ℝ → ℝ) (v₀ : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  v₀ + (S.noise * w t + ∫ s in 0..t, F s) / S.mass

/-- The velocity at time `t`, for the initial velocity `v₀`, the path `w` of the random force and
the external force `F`. -/
noncomputable def velocity (F : ℝ → ℝ) (v₀ : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  dampedSolution S.rate (drive S F v₀ w) t

/-- The position at time `t`. -/
noncomputable def position (F : ℝ → ℝ) (x₀ v₀ : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  x₀ + ∫ s in 0..t, velocity S F v₀ w s

/-- The integral `∫₀ᵗ e^{-κ(t-s)} dw(s)`, defined by integration by parts. -/
noncomputable def noiseIntegral (κ : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  wienerIntegral (fun s => exp (-κ * (t - s))) (fun s => κ * exp (-κ * (t - s))) w t

private theorem continuous_drive (hF : Continuous F) (hw : Continuous w) (v₀ : ℝ) :
    Continuous (drive S F v₀ w) := by
  have : Continuous fun t => ∫ s in 0..t, F s :=
    continuous_primitive (fun a b => hF.intervalIntegrable a b) 0
  unfold drive
  fun_prop

theorem continuous_velocity (hF : Continuous F) (hw : Continuous w) (v₀ : ℝ) :
    Continuous (velocity S F v₀ w) :=
  continuous_dampedSolution (continuous_drive S hF hw v₀) _

theorem velocity_zero (v₀ : ℝ) (hw0 : w 0 = 0) : velocity S F v₀ w 0 = v₀ := by
  simp [velocity, dampedSolution, expConvolution, drive, hw0]

/-- **Existence**: `velocity` and `position` solve the Langevin equation. -/
theorem isLangevinMotion_velocity (hF : Continuous F) (hw : Continuous w) (hw0 : w 0 = 0)
    (x₀ v₀ : ℝ) :
    IsLangevinMotion S F w (position S F x₀ v₀ w) (velocity S F v₀ w) := by
  refine ⟨(continuous_velocity S hF hw v₀).continuousOn, fun t _ => ?_, fun t _ => ?_⟩
  · have h : velocity S F v₀ w t
        = drive S F v₀ w t - S.rate * ∫ s in 0..t, velocity S F v₀ w s :=
      dampedSolution_isSolution (continuous_drive S hF hw v₀) S.rate t
    have hm := S.mass_pos.ne'
    rw [velocity_zero S v₀ hw0, h, drive, Particle.rate]
    field_simp
    ring
  · simp [position]

/-- **Uniqueness** of the velocity. -/
theorem IsLangevinMotion.velocity_eq (h : IsLangevinMotion S F w x v) (hF : Continuous F)
    (hw : Continuous w) (ht : 0 ≤ t) : v t = velocity S F (v 0) w t := by
  refine eq_dampedSolution_of_isSolution (continuous_drive S hF hw _) h.continuous_velocity
    (fun s hs => ?_) ht
  have hm := S.mass_pos.ne'
  refine mul_left_cancel₀ hm ?_
  rw [h.momentum s hs, drive, Particle.rate]
  field_simp
  ring

/-- **Uniqueness** of the position. -/
theorem IsLangevinMotion.position_eq (h : IsLangevinMotion S F w x v) (hF : Continuous F)
    (hw : Continuous w) (ht : 0 ≤ t) : x t = BrownianMotion.position S F (x 0) (v 0) w t := by
  rw [h.position t ht, BrownianMotion.position]
  congr 1
  refine integral_congr fun s hs => ?_
  rw [uIcc_of_le ht] at hs
  exact h.velocity_eq S hF hw hs.1

/-! ### The explicit formula -/

theorem noiseIntegral_eq (κ : ℝ) (w : ℝ → ℝ) (t : ℝ) :
    noiseIntegral κ w t = dampedSolution κ w t := by
  simp only [noiseIntegral, wienerIntegral, dampedSolution, expConvolution, sub_self, mul_zero,
    exp_zero, one_mul, mul_assoc, intervalIntegral.integral_const_mul]

private theorem integral_exp_decay (hκ : κ ≠ 0) (t : ℝ) :
    ∫ s in 0..t, exp (-κ * (t - s)) = (1 - exp (-κ * t)) / κ := by
  have h : ∀ s, HasDerivAt (fun s => exp (-κ * (t - s)) / κ) (exp (-κ * (t - s))) s := by
    intro s
    have := ((((hasDerivAt_id s).const_sub t).const_mul (-κ)).exp).div_const κ
    refine this.congr_deriv ?_
    simp only [id]
    field_simp
  rw [integral_eq_sub_of_hasDerivAt (fun s _ => h s)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [sub_self, mul_zero, exp_zero, sub_zero]
  ring

/-- **The solution of the Langevin equation**: the initial velocity decays, and the random force and
the external force add their exponentially damped integrals. -/
theorem velocity_eq_add (hF : Continuous F) (hw : Continuous w) (v₀ t : ℝ) :
    velocity S F v₀ w t = exp (-S.rate * t) * v₀ + S.noise / S.mass * noiseIntegral S.rate w t
      + expConvolution S.rate F t / S.mass := by
  have hκ := S.rate_pos.ne'
  set P : ℝ → ℝ := fun t => ∫ s in 0..t, F s with hP
  have hPc : Continuous P := continuous_primitive (fun a b => hF.intervalIntegrable a b) 0
  -- Integration by parts turns the integral of the impulse into the damped integral of the force.
  have hparts : expConvolution S.rate F t = P t - S.rate * expConvolution S.rate P t := by
    have hu : ∀ s, HasDerivAt (fun s => exp (-S.rate * (t - s)))
        (S.rate * exp (-S.rate * (t - s))) s := by
      intro s
      have := (((hasDerivAt_id s).const_sub t).const_mul (-S.rate)).exp
      refine this.congr_deriv ?_
      simp only [id]
      ring
    have h := integral_mul_deriv_eq_deriv_mul (a := 0) (b := t) (fun s _ => hu s)
      (fun s _ => (hF.integral_hasStrictDerivAt 0 s).hasDerivAt)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (hF.intervalIntegrable _ _)
    have h0 : P 0 = 0 := by simp [hP]
    rw [expConvolution, h]
    change exp (-S.rate * (t - t)) * P t - exp (-S.rate * (t - 0)) * P 0 - _ = _
    simp only [sub_self, mul_zero, exp_zero, one_mul, h0, sub_zero, expConvolution, mul_assoc,
      intervalIntegral.integral_const_mul]
    rfl
  have hlin : expConvolution S.rate (drive S F v₀ w) t
      = v₀ * ((1 - exp (-S.rate * t)) / S.rate) + S.noise / S.mass * expConvolution S.rate w t
        + expConvolution S.rate P t / S.mass := by
    have hsplit : ∀ s, exp (-S.rate * (t - s)) * drive S F v₀ w s
        = v₀ * exp (-S.rate * (t - s)) + S.noise / S.mass * (exp (-S.rate * (t - s)) * w s)
          + (exp (-S.rate * (t - s)) * P s) / S.mass := by
      intro s
      simp only [drive, hP]
      ring
    simp only [expConvolution, hsplit]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_div, integral_exp_decay hκ]
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [velocity, dampedSolution, hlin, noiseIntegral_eq, dampedSolution, hparts]
  simp only [drive, hP]
  field_simp
  ring

/-- The displacement follows from the balance of momentum:
`x(t) - x(0) = (m v(0) - m v(t) + ∫₀ᵗ F + σ w(t)) / γ`. -/
theorem IsLangevinMotion.sub_position_zero (h : IsLangevinMotion S F w x v) (ht : 0 ≤ t) :
    x t - x 0 = (S.mass * v 0 - S.mass * v t + (∫ s in 0..t, F s) + S.noise * w t)
      / S.friction := by
  rw [h.position t ht, add_sub_cancel_left, eq_div_iff S.friction_pos.ne', h.momentum t ht]
  ring

/-! ### The random motion -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

namespace Ensemble

variable (E : Ensemble P)

include E in
theorem isProbabilityMeasure : IsProbabilityMeasure P :=
  E.isRandomForce.brownian.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure

/-- The random velocity at time `t`. -/
noncomputable def velocity (S : Particle) (F : ℝ → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  BrownianMotion.velocity S F (E.initialVelocity ω) (path E.force ω) t

/-- The random position at time `t`. -/
noncomputable def position (S : Particle) (F : ℝ → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  BrownianMotion.position S F (E.initialPosition ω) (E.initialVelocity ω) (path E.force ω) t

theorem continuous_path (ω : Ω) : Continuous (path E.force ω) :=
  Mathematics.continuous_path (E.isRandomForce.continuous ω)

theorem path_zero (ω : Ω) : path E.force ω 0 = 0 := by
  simp [path, E.isRandomForce.start]

/-- Every outcome of the ensemble solves the Langevin equation. -/
theorem isLangevinMotion (S : Particle) {F : ℝ → ℝ} (hF : Continuous F) (ω : Ω) :
    IsLangevinMotion S F (path E.force ω) (fun t => E.position S F t ω)
      (fun t => E.velocity S F t ω) :=
  isLangevinMotion_velocity S hF (E.continuous_path ω) (E.path_zero ω) _ _

/-- The integral of a smooth function against the random force is Gaussian and independent of the
initial data. -/
theorem hasLaw_wienerIntegral_and_indepFun {f f' : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (f' s) s)
    (hf' : Continuous f') {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (fun ω => wienerIntegral f f' (path E.force ω) t)
        (gaussianReal 0 (∫ s in 0..t, f s ^ 2).toNNReal) P
      ∧ IndepFun E.initialVelocity (fun ω => wienerIntegral f f' (path E.force ω) t) P := by
  have hR := E.isRandomForce
  refine ⟨Mathematics.hasLaw_wienerIntegral hR.brownian.toIsPreBrownianReal hR.continuous
    hR.start hf hf' ht, ?_⟩
  obtain ⟨Φ, hΦ, heq⟩ := exists_measurable_wienerIntegral (Ω := Ω) hf hf' ht
  have h : (fun ω => wienerIntegral f f' (path E.force ω) t)
      = fun ω => Φ fun s => E.force s ω :=
    funext fun ω => heq E.force ω (hR.continuous ω) (hR.start ω)
  rw [h]
  exact E.independent.comp measurable_snd hΦ

private theorem hasDerivAt_decay (κ t s : ℝ) :
    HasDerivAt (fun s => exp (-κ * (t - s))) (κ * exp (-κ * (t - s))) s := by
  have := (((hasDerivAt_id s).const_sub t).const_mul (-κ)).exp
  refine this.congr_deriv ?_
  simp only [id]
  ring

/-- **The random part of the velocity** is Gaussian with variance `(1 - e^{-2κt}) / (2κ)`. -/
theorem hasLaw_noiseIntegral {κ t : ℝ} (hκ : κ ≠ 0) (ht : 0 ≤ t) :
    HasLaw (fun ω => noiseIntegral κ (path E.force ω) t)
      (gaussianReal 0 ((1 - exp (-(2 * κ) * t)) / (2 * κ)).toNNReal) P := by
  have h := (E.hasLaw_wienerIntegral_and_indepFun (hasDerivAt_decay κ t) (by fun_prop) ht).1
  have hv : ∫ s in 0..t, exp (-κ * (t - s)) ^ 2 = (1 - exp (-(2 * κ) * t)) / (2 * κ) := by
    rw [← integral_exp_decay (mul_ne_zero two_ne_zero hκ)]
    refine integral_congr fun s _ => ?_
    rw [← exp_natCast_mul]
    ring_nf
  rw [hv] at h
  exact h

/-- The random part of the velocity is independent of the initial velocity. -/
theorem indepFun_noiseIntegral (κ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    IndepFun E.initialVelocity (fun ω => noiseIntegral κ (path E.force ω) t) P :=
  (E.hasLaw_wienerIntegral_and_indepFun (hasDerivAt_decay κ t) (by fun_prop) ht).2

/-- Without external force, `v(t) = e^{-κt} v(0) + (σ/m) ∫₀ᵗ e^{-κ(t-s)} dW(s)`. -/
theorem velocity_zero_force (S : Particle) (t : ℝ) (ω : Ω) :
    E.velocity S 0 t ω = exp (-S.rate * t) * E.initialVelocity ω
      + S.noise / S.mass * noiseIntegral S.rate (path E.force ω) t := by
  rw [velocity, velocity_eq_add S (F := 0) continuous_zero (E.continuous_path ω)]
  simp [expConvolution]

/-- The variance `σ²/(2γm) (1 - e^{-2κt})` that the random force gives the velocity. -/
noncomputable def noiseVariance (S : Particle) (t : ℝ) : ℝ :=
  S.noise ^ 2 / (2 * S.friction * S.mass) * (1 - exp (-(2 * S.rate) * t))

theorem noiseVariance_nonneg (S : Particle) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ noiseVariance S t := by
  have h1 := S.friction_pos
  have h2 := S.mass_pos
  have h3 : exp (-(2 * S.rate) * t) ≤ 1 := by
    refine exp_le_one_iff.2 ?_
    have := mul_nonneg S.rate_pos.le ht
    linarith
  exact mul_nonneg (by positivity) (by linarith)

/-- The term of the velocity that comes from the random force. -/
theorem hasLaw_noise_mul_noiseIntegral (S : Particle) {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (fun ω => S.noise / S.mass * noiseIntegral S.rate (path E.force ω) t)
      (gaussianReal 0 (noiseVariance S t).toNNReal) P := by
  have h := gaussianReal_const_mul (E.hasLaw_noiseIntegral S.rate_pos.ne' ht) (S.noise / S.mass)
  rw [mul_zero] at h
  convert h using 2
  have hm := S.mass_pos.ne'
  have hγ := S.friction_pos.ne'
  have hv : noiseVariance S t
      = (S.noise / S.mass) ^ 2 * ((1 - exp (-(2 * S.rate) * t)) / (2 * S.rate)) := by
    rw [noiseVariance, Particle.rate]
    field_simp
  rw [hv, Real.toNNReal_mul (sq_nonneg _), Real.toNNReal_of_nonneg (sq_nonneg _)]

/-- **The distribution of the velocity for a given initial velocity** `c`: Gaussian, with mean
`e^{-κt} c` and variance `σ²/(2γm) (1 - e^{-2κt})`. -/
theorem hasLaw_velocity_of_const (S : Particle) {c t : ℝ} (hc : ∀ ω, E.initialVelocity ω = c)
    (ht : 0 ≤ t) :
    HasLaw (E.velocity S 0 t)
      (gaussianReal (exp (-S.rate * t) * c) (noiseVariance S t).toNNReal) P := by
  have h := gaussianReal_const_add (E.hasLaw_noise_mul_noiseIntegral S ht)
    (exp (-S.rate * t) * c)
  rw [zero_add] at h
  refine h.congr (ae_of_all _ fun ω => ?_)
  rw [E.velocity_zero_force, hc]

end Ensemble

end PhysicsMath.StatisticalMechanics.BrownianMotion
