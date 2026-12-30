module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.LinearAlgebra.Matrix.ZPow
public import Mathlib.Topology.Instances.Matrix
public import PhysicsMath.Mathematics.PiecewiseGluing

/-!
# Stabilization by shaking: the inverted pendulum

The support of a pendulum that stands upright is accelerated up and down, with a constant
acceleration during the first half period of length `s` and the opposite one during the second.
Near the upper position the angle `x` obeys

`x'' = (ω₀² + d²) x` on `(2ns, (2n+1)s)`,  `x'' = (ω₀² - d²) x` on `((2n+1)s, (2n+2)s)`,

with `ω₀² = g/l` and `d² > ω₀²`, the acceleration of the support divided by the length. The motion
over one period is a `2 × 2` matrix of determinant one with the trace

`2 cosh κs cos νs + (κ/ν - ν/κ) sinh κs sin νs`,  `κ² = d² + ω₀²`, `ν² = d² - ω₀²`.

The consequences for stability are in `ShakenPendulumStability.lean`, and that fast shaking
stabilizes the upper position is shown in `Kapitza.lean`. Without gravity these are the equations of
an ion in an oscillating field, `AtomicPhysics/IonTraps/SquareWaveTrap.lean`.

## Inputs
The linearized equation of the pendulum in the frame of its support, where the acceleration of the
support adds to the gravitational acceleration, with a piecewise constant acceleration. The angle
and the angular velocity are continuous at the switching times. `ShakenPendulumEquation.lean`
derives the nonlinear equation from stationary action for a `C³` motion of the support; the
linearization and the idealized switching are inputs.

## Main definitions
- `IsShakenPendulumMotion ω₀ d s x v`
- `periodMatrix ω₀ d s`: the map over one period

## Main results
- `det_periodMatrix`, `trace_periodMatrix`
- `IsShakenPendulumMotion.state_period`: the motion follows the matrix
- `exists_isShakenPendulumMotion`: there is a motion with any initial data

## Not covered
The nonlinear pendulum, a sinusoidal motion of the support (Mathieu's equation), damping.

## References
- V. I. Arnold, *Mathematical Methods of Classical Mechanics*
-/

@[expose] public section

open Matrix Real Set Filter
open scoped Topology

namespace PhysicsMath.ClassicalMechanics.Oscillations

open PhysicsMath.Mathematics

/-- **A motion of the shaken inverted pendulum** with the angle `x` and the angular velocity
`v`. -/
structure IsShakenPendulumMotion (ω₀ d s : ℝ) (x v : ℝ → ℝ) : Prop where
  /-- `v` is the derivative of `x`. -/
  hasDerivAt_position : ∀ t, HasDerivAt x (v t) t
  /-- The velocity has no jumps. -/
  continuous_velocity : Continuous v
  /-- The equation of motion in the first half of a period. -/
  first_half : ∀ n : ℤ, ∀ t ∈ Ioo (2 * n * s) ((2 * n + 1) * s),
    HasDerivAt v ((ω₀ ^ 2 + d ^ 2) * x t) t
  /-- The equation of motion in the second half of a period. -/
  second_half : ∀ n : ℤ, ∀ t ∈ Ioo ((2 * n + 1) * s) ((2 * n + 2) * s),
    HasDerivAt v ((ω₀ ^ 2 - d ^ 2) * x t) t

/-- The rate `κ = √(d² + ω₀²)` of the first half period. -/
noncomputable def growthRate (ω₀ d : ℝ) : ℝ := √(d ^ 2 + ω₀ ^ 2)

/-- The frequency `ν = √(d² - ω₀²)` of the second half period. -/
noncomputable def shakenFrequency (ω₀ d : ℝ) : ℝ := √(d ^ 2 - ω₀ ^ 2)

/-- The flow of `x'' = κ² x` on `(x, x')`. -/
noncomputable def hyperbolicFlow (κ τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![cosh (κ * τ), sinh (κ * τ) / κ; κ * sinh (κ * τ), cosh (κ * τ)]

/-- The flow of `x'' = -ν² x` on `(x, x')`. -/
noncomputable def oscillatorFlow (ν τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![cos (ν * τ), sin (ν * τ) / ν; -(ν * sin (ν * τ)), cos (ν * τ)]

/-- **The map over one period.** -/
noncomputable def periodMatrix (ω₀ d s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  oscillatorFlow (shakenFrequency ω₀ d) s * hyperbolicFlow (growthRate ω₀ d) s

variable {ω₀ d s κ ν : ℝ} {x v : ℝ → ℝ}

theorem growthRate_pos (h : ω₀ ^ 2 < d ^ 2) : 0 < growthRate ω₀ d :=
  sqrt_pos.2 (by nlinarith [sq_nonneg ω₀])

private theorem shakenFrequency_pos (h : ω₀ ^ 2 < d ^ 2) : 0 < shakenFrequency ω₀ d :=
  sqrt_pos.2 (sub_pos.2 h)

private theorem det_hyperbolicFlow (hκ : κ ≠ 0) (τ : ℝ) : (hyperbolicFlow κ τ).det = 1 := by
  rw [hyperbolicFlow, det_fin_two_of, ← cosh_sq_sub_sinh_sq (κ * τ)]
  field_simp

private theorem det_oscillatorFlow (hν : ν ≠ 0) (τ : ℝ) : (oscillatorFlow ν τ).det = 1 := by
  rw [oscillatorFlow, det_fin_two_of, ← cos_sq_add_sin_sq (ν * τ)]
  field_simp
  ring

/-- **The determinant of the period map is one**: it preserves the area of the phase plane. -/
theorem det_periodMatrix (h : ω₀ ^ 2 < d ^ 2) (s : ℝ) : (periodMatrix ω₀ d s).det = 1 := by
  rw [periodMatrix, det_mul, det_oscillatorFlow (shakenFrequency_pos h).ne',
    det_hyperbolicFlow (growthRate_pos h).ne', one_mul]

/-- **The trace of the period map.** -/
theorem trace_periodMatrix (h : ω₀ ^ 2 < d ^ 2) (s : ℝ) :
    (periodMatrix ω₀ d s).trace
      = 2 * cosh (growthRate ω₀ d * s) * cos (shakenFrequency ω₀ d * s)
        + (growthRate ω₀ d / shakenFrequency ω₀ d - shakenFrequency ω₀ d / growthRate ω₀ d)
          * sinh (growthRate ω₀ d * s) * sin (shakenFrequency ω₀ d * s) := by
  have h1 := (growthRate_pos h).ne'
  have h2 := (shakenFrequency_pos h).ne'
  rw [periodMatrix, oscillatorFlow, hyperbolicFlow, mul_fin_two, trace_fin_two_of]
  field_simp
  ring

/-! ### The motions follow the flows -/

private theorem eq_of_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (h : ∀ t ∈ Ioo a b, HasDerivAt f 0 t) : f b = f a := by
  rcases hab.eq_or_lt with rfl | hlt
  · rfl
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hlt hf.continuousOn h
  rw [eq_comm, div_eq_zero_iff] at he
  exact sub_eq_zero.1 (he.resolve_right (sub_pos.2 hlt).ne')

private theorem state_hyperbolic (hκ : κ ≠ 0) {a τ : ℝ} (hτ : 0 ≤ τ)
    (hx : ∀ t, HasDerivAt x (v t) t) (hv : Continuous v)
    (h : ∀ t ∈ Ioo a (a + τ), HasDerivAt v (κ ^ 2 * x t) t) :
    ![x (a + τ), v (a + τ)] = hyperbolicFlow κ τ *ᵥ ![x a, v a] := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  have hexp : ∀ c t : ℝ, HasDerivAt (fun t => exp (c * (t - a))) (exp (c * (t - a)) * c) t :=
    fun c t => by simpa using (((hasDerivAt_id t).sub_const a).const_mul c).exp
  have h1 := eq_of_hasDerivAt_zero (f := fun t => (v t - κ * x t) * exp (κ * (t - a)))
    (le_add_of_nonneg_right hτ) (by fun_prop) fun t ht =>
      (((h t ht).sub ((hx t).const_mul κ)).mul (hexp κ t)).congr_deriv (by
        simp only [Pi.sub_apply]
        ring)
  have h2 := eq_of_hasDerivAt_zero (f := fun t => (v t + κ * x t) * exp (-κ * (t - a)))
    (le_add_of_nonneg_right hτ) (by fun_prop) fun t ht =>
      (((h t ht).add ((hx t).const_mul κ)).mul (hexp (-κ) t)).congr_deriv (by
        simp only [Pi.add_apply]
        ring)
  simp only [add_sub_cancel_left, sub_self, mul_zero, exp_zero, mul_one, neg_mul, exp_neg] at h1 h2
  have he := (exp_pos (κ * τ)).ne'
  have e1 : v (a + τ) - κ * x (a + τ) = (v a - κ * x a) * (exp (κ * τ))⁻¹ := by
    rw [← h1, mul_inv_cancel_right₀ he]
  have e2 : v (a + τ) + κ * x (a + τ) = (v a + κ * x a) * exp (κ * τ) := by
    rw [← h2, inv_mul_cancel_right₀ he]
  have hxb : x (a + τ) = x a * cosh (κ * τ) + v a * (sinh (κ * τ) / κ) := by
    have e : x (a + τ)
        = ((v (a + τ) + κ * x (a + τ)) - (v (a + τ) - κ * x (a + τ))) / (2 * κ) := by
      field_simp
      ring
    rw [e, e1, e2, cosh_eq, sinh_eq, exp_neg]
    field_simp
    ring
  have hvb : v (a + τ) = x a * (κ * sinh (κ * τ)) + v a * cosh (κ * τ) := by
    have e : v (a + τ)
        = ((v (a + τ) + κ * x (a + τ)) + (v (a + τ) - κ * x (a + τ))) / 2 := by ring
    rw [e, e1, e2, cosh_eq, sinh_eq, exp_neg]
    field_simp
    ring
  ext i
  fin_cases i <;> simp [hyperbolicFlow, mulVec, dotProduct, Fin.sum_univ_two, hxb, hvb] <;> ring

private theorem state_oscillator (hν : ν ≠ 0) {a τ : ℝ} (hτ : 0 ≤ τ)
    (hx : ∀ t, HasDerivAt x (v t) t) (hv : Continuous v)
    (h : ∀ t ∈ Ioo a (a + τ), HasDerivAt v (-ν ^ 2 * x t) t) :
    ![x (a + τ), v (a + τ)] = oscillatorFlow ν τ *ᵥ ![x a, v a] := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  have hc : ∀ t : ℝ, HasDerivAt (fun t => cos (ν * (t - a))) (-sin (ν * (t - a)) * ν) t :=
    fun t => by simpa using (((hasDerivAt_id t).sub_const a).const_mul ν).cos
  have hs : ∀ t : ℝ, HasDerivAt (fun t => sin (ν * (t - a))) (cos (ν * (t - a)) * ν) t :=
    fun t => by simpa using (((hasDerivAt_id t).sub_const a).const_mul ν).sin
  have h1 := eq_of_hasDerivAt_zero
    (f := fun t => v t * cos (ν * (t - a)) + ν * x t * sin (ν * (t - a)))
    (le_add_of_nonneg_right hτ) (by fun_prop) fun t ht =>
      (((h t ht).mul (hc t)).add (((hx t).const_mul ν).mul (hs t))).congr_deriv (by ring)
  have h2 := eq_of_hasDerivAt_zero
    (f := fun t => v t * sin (ν * (t - a)) - ν * x t * cos (ν * (t - a)))
    (le_add_of_nonneg_right hτ) (by fun_prop) fun t ht =>
      (((h t ht).mul (hs t)).sub (((hx t).const_mul ν).mul (hc t))).congr_deriv (by ring)
  simp only [add_sub_cancel_left, sub_self, mul_zero, cos_zero, sin_zero, mul_one, add_zero,
    zero_sub] at h1 h2
  have hsq := sin_sq_add_cos_sq (ν * τ)
  simp only [oscillatorFlow]
  generalize cos (ν * τ) = C at h1 h2 hsq ⊢
  generalize sin (ν * τ) = S at h1 h2 hsq ⊢
  have hxb : x (a + τ) = x a * C + v a * (S / ν) := by
    field_simp
    linear_combination S * h1 - C * h2 - ν * x (a + τ) * hsq
  have hvb : v (a + τ) = x a * -(ν * S) + v a * C := by
    linear_combination C * h1 + S * h2 - v (a + τ) * hsq
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, hxb, hvb] <;> ring

/-- The state during the first half of a period. -/
theorem IsShakenPendulumMotion.state_first (h : IsShakenPendulumMotion ω₀ d s x v)
    (hκ : growthRate ω₀ d ≠ 0) (n : ℤ) {τ : ℝ} (hτ : τ ∈ Icc 0 s) :
    ![x (2 * n * s + τ), v (2 * n * s + τ)]
      = hyperbolicFlow (growthRate ω₀ d) τ *ᵥ ![x (2 * n * s), v (2 * n * s)] := by
  refine state_hyperbolic hκ hτ.1 h.hasDerivAt_position
    h.continuous_velocity fun t ht => ?_
  have e : growthRate ω₀ d ^ 2 = ω₀ ^ 2 + d ^ 2 := by
    rw [growthRate, sq_sqrt (by positivity), add_comm]
  rw [e]
  exact h.first_half n t ⟨ht.1, ht.2.trans_le (by linear_combination hτ.2)⟩

/-- The state during the second half of a period. -/
theorem IsShakenPendulumMotion.state_second (h : IsShakenPendulumMotion ω₀ d s x v)
    (hd : ω₀ ^ 2 < d ^ 2) (n : ℤ) {τ : ℝ} (hτ : τ ∈ Icc 0 s) :
    ![x ((2 * n + 1) * s + τ), v ((2 * n + 1) * s + τ)]
      = oscillatorFlow (shakenFrequency ω₀ d) τ
        *ᵥ ![x ((2 * n + 1) * s), v ((2 * n + 1) * s)] := by
  refine state_oscillator (shakenFrequency_pos hd).ne' hτ.1 h.hasDerivAt_position
    h.continuous_velocity fun t ht => ?_
  have e : -shakenFrequency ω₀ d ^ 2 = ω₀ ^ 2 - d ^ 2 := by
    rw [shakenFrequency, sq_sqrt (sub_pos.2 hd).le, neg_sub]
  rw [e]
  exact h.second_half n t ⟨ht.1, ht.2.trans_le (by linear_combination hτ.2)⟩

/-- **The motion follows the period map**: the state at the times `2ns` is multiplied by
`periodMatrix` in every period. -/
theorem IsShakenPendulumMotion.state_period (h : IsShakenPendulumMotion ω₀ d s x v)
    (hd : ω₀ ^ 2 < d ^ 2) (hs : 0 ≤ s) (n : ℤ) :
    ![x (2 * (n + 1 : ℤ) * s), v (2 * (n + 1 : ℤ) * s)]
      = periodMatrix ω₀ d s *ᵥ ![x (2 * n * s), v (2 * n * s)] := by
  have h1 := h.state_first (growthRate_pos hd).ne' n (right_mem_Icc.2 hs)
  have h2 := h.state_second hd n (right_mem_Icc.2 hs)
  rw [show (2 * n + 1) * s = 2 * n * s + s by ring] at h2
  rw [show 2 * ((n + 1 : ℤ) : ℝ) * s = 2 * n * s + s + s by push_cast; ring, h2, h1,
    mulVec_mulVec, periodMatrix]

/-! ### Existence of motions -/

/-- The state on the `k`-th half period, for the states `z n` at the beginning of the periods. -/
private noncomputable def piece (ω₀ d s : ℝ) (z : ℤ → Fin 2 → ℝ) (k : ℤ) (t : ℝ) : Fin 2 → ℝ :=
  if Even k then hyperbolicFlow (growthRate ω₀ d) (t - k * s) *ᵥ z (k / 2)
  else oscillatorFlow (shakenFrequency ω₀ d) (t - k * s)
    *ᵥ (hyperbolicFlow (growthRate ω₀ d) s *ᵥ z (k / 2))

/-- The components of `hyperbolicFlow` solve `x'' = κ² x`. -/
private theorem hasDerivAt_hyperbolicFlow (hκ : κ ≠ 0) (c : ℝ) (w : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun t => (hyperbolicFlow κ (t - c) *ᵥ w) 0)
        ((hyperbolicFlow κ (t - c) *ᵥ w) 1) t
      ∧ HasDerivAt (fun t => (hyperbolicFlow κ (t - c) *ᵥ w) 1)
        (κ ^ 2 * (hyperbolicFlow κ (t - c) *ᵥ w) 0) t := by
  have hlin : HasDerivAt (fun t => κ * (t - c)) κ t := by
    simpa using ((hasDerivAt_id t).sub_const c).const_mul κ
  have e0 : ∀ u, (hyperbolicFlow κ (u - c) *ᵥ w) 0
      = cosh (κ * (u - c)) * w 0 + sinh (κ * (u - c)) / κ * w 1 := fun u => by
    simp [hyperbolicFlow, mulVec, dotProduct, Fin.sum_univ_two]
  have e1 : ∀ u, (hyperbolicFlow κ (u - c) *ᵥ w) 1
      = κ * sinh (κ * (u - c)) * w 0 + cosh (κ * (u - c)) * w 1 := fun u => by
    simp [hyperbolicFlow, mulVec, dotProduct, Fin.sum_univ_two]
  simp only [e0, e1]
  constructor
  · refine ((hlin.cosh.mul_const (w 0)).add
      ((hlin.sinh.div_const κ).mul_const (w 1))).congr_deriv ?_
    field_simp
  · refine (((hlin.sinh.const_mul κ).mul_const (w 0)).add
      (hlin.cosh.mul_const (w 1))).congr_deriv ?_
    field_simp

/-- The components of `oscillatorFlow` solve `x'' = -ν² x`. -/
private theorem hasDerivAt_oscillatorFlow (hν : ν ≠ 0) (c : ℝ) (w : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun t => (oscillatorFlow ν (t - c) *ᵥ w) 0)
        ((oscillatorFlow ν (t - c) *ᵥ w) 1) t
      ∧ HasDerivAt (fun t => (oscillatorFlow ν (t - c) *ᵥ w) 1)
        (-ν ^ 2 * (oscillatorFlow ν (t - c) *ᵥ w) 0) t := by
  have hlin : HasDerivAt (fun t => ν * (t - c)) ν t := by
    simpa using ((hasDerivAt_id t).sub_const c).const_mul ν
  have e0 : ∀ u, (oscillatorFlow ν (u - c) *ᵥ w) 0
      = cos (ν * (u - c)) * w 0 + sin (ν * (u - c)) / ν * w 1 := fun u => by
    simp [oscillatorFlow, mulVec, dotProduct, Fin.sum_univ_two]
  have e1 : ∀ u, (oscillatorFlow ν (u - c) *ᵥ w) 1
      = -(ν * sin (ν * (u - c))) * w 0 + cos (ν * (u - c)) * w 1 := fun u => by
    simp [oscillatorFlow, mulVec, dotProduct, Fin.sum_univ_two]
  simp only [e0, e1]
  constructor
  · refine ((hlin.cos.mul_const (w 0)).add
      ((hlin.sin.div_const ν).mul_const (w 1))).congr_deriv ?_
    field_simp
  · refine (((hlin.sin.const_mul ν).neg.mul_const (w 0)).add
      (hlin.cos.mul_const (w 1))).congr_deriv ?_
    field_simp
    ring

/-- **There is a motion with any initial angle and angular velocity.** -/
theorem exists_isShakenPendulumMotion (hd : ω₀ ^ 2 < d ^ 2) (hs : 0 < s) (y : Fin 2 → ℝ) :
    ∃ x v, IsShakenPendulumMotion ω₀ d s x v ∧ x 0 = y 0 ∧ v 0 = y 1 := by
  set κ := growthRate ω₀ d with hκ
  set ν := shakenFrequency ω₀ d with hν
  have hκ0 : κ ≠ 0 := (growthRate_pos hd).ne'
  have hν0 : ν ≠ 0 := (shakenFrequency_pos hd).ne'
  set P := periodMatrix ω₀ d s with hP
  have hPu : IsUnit P.det := by
    rw [hP, det_periodMatrix hd]
    exact isUnit_one
  set z : ℤ → Fin 2 → ℝ := fun n => (P ^ n) *ᵥ y with hz
  have hzs : ∀ n, z (n + 1) = P *ᵥ z n := fun n => by
    simp only [hz]
    rw [add_comm, Matrix.zpow_one_add hPu, mulVec_mulVec]
  have h0 : hyperbolicFlow κ 0 = 1 := by
    simp [hyperbolicFlow, one_fin_two]
  have h0' : oscillatorFlow ν 0 = 1 := by
    simp [oscillatorFlow, one_fin_two]
  set g := piece ω₀ d s z with hg
  have hagree : ∀ k : ℤ, g k ((k + 1) * s) = g (k + 1) ((k + 1) * s) := by
    intro k
    have e1 : (k + 1) * s - k * s = s := by ring
    have e2 : (k + 1) * s - ((k + 1 : ℤ) : ℝ) * s = 0 := by
      push_cast
      ring
    rcases Int.even_or_odd k with hk | hk
    · have hk1 : ¬Even (k + 1) := by simpa [Int.even_add_one] using hk
      have hdiv : (k + 1) / 2 = k / 2 := by
        obtain ⟨m, rfl⟩ := hk
        omega
      simp only [hg, piece, ite_eq_left hk, ite_eq_right hk1, e1, e2, ← hν, ← hκ, h0', one_mulVec,
        hdiv]
    · have hk0 : ¬Even k := Int.not_even_iff_odd.2 hk
      have hk1 : Even (k + 1) := hk.add_one
      have hdiv : (k + 1) / 2 = k / 2 + 1 := by
        obtain ⟨m, rfl⟩ := hk
        omega
      simp only [hg, piece, ite_eq_right hk0, ite_eq_left hk1, e1, e2, ← hν, ← hκ, h0, one_mulVec,
        hdiv, hzs]
      rw [mulVec_mulVec]
      rfl
  -- the two components of every piece and their derivatives
  set acc : ℤ → ℝ → ℝ := fun k t => (if Even k then κ ^ 2 else -ν ^ 2) * g k t 0 with hacc
  have hder : ∀ (k : ℤ) (t : ℝ), HasDerivAt (fun t => g k t 0) (g k t 1) t
      ∧ HasDerivAt (fun t => g k t 1) (acc k t) t := by
    intro k t
    by_cases hk : Even k
    · simp only [hacc, hg, piece, ite_eq_left hk, ← hκ]
      exact hasDerivAt_hyperbolicFlow hκ0 _ _ t
    · simp only [hacc, hg, piece, ite_eq_right hk, ← hκ, ← hν]
      exact hasDerivAt_oscillatorFlow hν0 _ _ t
  have ha : ∀ i : Fin 2, ∀ k : ℤ, g k ((k + 1) * s) i = g (k + 1) ((k + 1) * s) i :=
    fun i k => congrFun (hagree k) i
  set x := glue (fun k t => g k t 0) s with hx
  set v := glue (fun k t => g k t 1) s with hv
  have hvc : Continuous v := continuous_glue hs (ha 1) fun k =>
    continuous_iff_continuousAt.2 fun t => (hder k t).2.continuousAt
  have hvd : ∀ (k : ℤ), ∀ t ∈ Ioo (k * s) ((k + 1) * s),
      HasDerivAt v ((if Even k then κ ^ 2 else -ν ^ 2) * x t) t := by
    intro k t ht
    have htI := Ioo_subset_Icc_self ht
    have e : x t = g k t 0 := glue_eq_of_mem_Icc hs (ha 0) k htI
    rw [e]
    refine (hder k t).2.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu using glue_eq_of_mem_Icc hs (ha 1) k hu
  have hinit : ∀ i : Fin 2, glue (fun k t => g k t i) s 0 = y i := fun i => by
    have h : g 0 0 = y := by
      simp [hg, piece, h0, hz, ← hκ]
    rw [glue, zero_div, Int.floor_zero]
    exact congrFun h i
  refine ⟨x, v, ⟨hasDerivAt_glue hs (ha 0) (ha 1) fun k t => (hder k t).1, hvc, ?_, ?_⟩,
    hinit 0, hinit 1⟩
  · intro n t ht
    have h := hvd (2 * n) t (by push_cast; exact ht)
    have e : κ ^ 2 = ω₀ ^ 2 + d ^ 2 := by
      rw [hκ, growthRate, sq_sqrt (by positivity), add_comm]
    rwa [ite_eq_left (even_two_mul n), e] at h
  · intro n t ht
    have h := hvd (2 * n + 1) t (by
      push_cast
      rwa [show (2 * (n : ℝ) + 1 + 1) = 2 * n + 2 by ring])
    have e : -ν ^ 2 = ω₀ ^ 2 - d ^ 2 := by
      rw [hν, shakenFrequency, sq_sqrt (sub_pos.2 hd).le, neg_sub]
    rwa [ite_eq_right (Int.not_even_two_mul_add_one n), e] at h

end PhysicsMath.ClassicalMechanics.Oscillations
