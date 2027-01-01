module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.CurrentCertificate
public import PhysicsMath.Mathematics.SlopeCycleCalculus

/-!
# The product inequality for a closed curve that turns around the origin

A curve in the plane without zeros has at every moment an angular velocity `Ω` and a radial rate
`a`, the derivative of the logarithm of its distance from the origin. Here are the closed curves
with `Ω > 0` that solve `u'' + u' = λ m u` for a complex number `λ` with `Re λ = -ρ Im λ` and a
weight `m ≥ 0`. In the variables `Ω` and `w = a + ρ Ω`, with the parameter `x ∈ [0, ℓ]` and the
speed `k(x) > 0` of the time, they satisfy
`w' = k ((1 + ρ²) Ω² - w - w²)` and `Ω' = M - k (Ω + 2 a Ω)` with `M = k m Im λ ≥ 0`.

With the duration `A = ∫ k`, the total angle `Θ = ∫ k Ω` and `Λ = ∫ M` this file proves `Θ ≤ ρ A`
and, for `ρ ≤ 1`, `Θ² ≤ ρ Λ A`. This is the continuous form of `SlopeCycleCurrent.lean`, with the
same certificate. Pure mathematics; no physical assumption is used.

## Main definitions
- `IsTurningCurve ρ ℓ k M w Ω`

## Main results
- `IsTurningCurve.rho_mul_integral`: `ρ Λ = ∫ k (Ω² - a²)`
- `IsTurningCurve.angle_le`: **`Θ ≤ ρ A`**
- `IsTurningCurve.sq_angle_le`: **`Θ² ≤ ρ Λ A` if `ρ ≤ 1`**
-/

@[expose] public section

open Real Set

namespace PhysicsMath.Mathematics

/-- **A closed curve that turns around the origin**, in terms of its angular velocity `Ω` and of
`w = a + ρ Ω`, where `a` is the radial rate. The speed of the time is `k`, and `M` is the weight. -/
structure IsTurningCurve (ρ ℓ : ℝ) (k M w Ω : ℝ → ℝ) : Prop where
  rho_pos : 0 < ρ
  length_pos : 0 < ℓ
  continuous_speed : Continuous k
  continuous_weight : Continuous M
  speed_pos : ∀ x, 0 < k x
  weight_nonneg : ∀ x, 0 ≤ M x
  w_pos : ∀ x, 0 < w x
  omega_pos : ∀ x, 0 < Ω x
  hasDerivAt_w : ∀ x, HasDerivAt w (k x * ((1 + ρ ^ 2) * Ω x ^ 2 - w x - w x ^ 2)) x
  hasDerivAt_omega : ∀ x,
    HasDerivAt Ω (M x - k x * (Ω x + 2 * (w x - ρ * Ω x) * Ω x)) x
  w_closed : w ℓ = w 0
  omega_closed : Ω ℓ = Ω 0
  /-- The distance from the origin returns to its initial value. -/
  integral_radial : ∫ x in 0..ℓ, k x * (w x - ρ * Ω x) = 0

namespace IsTurningCurve

variable {ρ ℓ : ℝ} {k M w Ω : ℝ → ℝ}

theorem continuous_w (h : IsTurningCurve ρ ℓ k M w Ω) : Continuous w :=
  continuous_iff_continuousAt.2 fun x => (h.hasDerivAt_w x).continuousAt

theorem continuous_omega (h : IsTurningCurve ρ ℓ k M w Ω) : Continuous Ω :=
  continuous_iff_continuousAt.2 fun x => (h.hasDerivAt_omega x).continuousAt

theorem duration_pos (h : IsTurningCurve ρ ℓ k M w Ω) : 0 < ∫ x in 0..ℓ, k x :=
  intervalIntegral.intervalIntegral_pos_of_pos (h.continuous_speed.intervalIntegrable _ _)
    h.speed_pos h.length_pos

theorem angle_pos (h : IsTurningCurve ρ ℓ k M w Ω) : 0 < ∫ x in 0..ℓ, k x * Ω x :=
  intervalIntegral.intervalIntegral_pos_of_pos
    ((h.continuous_speed.mul h.continuous_omega).intervalIntegrable _ _)
    (fun x => mul_pos (h.speed_pos x) (h.omega_pos x)) h.length_pos

/-- If `g + B'` is not negative and `B` returns to its initial value, the integral of `g` is not
negative. -/
theorem _root_.PhysicsMath.Mathematics.integral_nonneg_of_add_deriv {g B B' : ℝ → ℝ} {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (hg : Continuous g) (hB : ∀ x ∈ Icc 0 ℓ, HasDerivAt B (B' x) x)
    (h : ∀ x ∈ Icc 0 ℓ, 0 ≤ g x + B' x) (h0 : B ℓ = B 0) : 0 ≤ ∫ x in 0..ℓ, g x := by
  have h1 := apply_le_apply_of_hasDerivAt_nonneg (f := fun x => (∫ y in 0..x, g y) + B x) hℓ
    (fun x hx => (hg.integral_hasStrictDerivAt 0 x).hasDerivAt.add (hB x hx)) h
  rw [intervalIntegral.integral_same, h0] at h1
  linarith

/-- `ρ Λ` is the integral of `Ω² - a²`. -/
theorem rho_mul_integral (h : IsTurningCurve ρ ℓ k M w Ω) :
    ρ * ∫ x in 0..ℓ, M x = ∫ x in 0..ℓ, k x * (Ω x ^ 2 - (w x - ρ * Ω x) ^ 2) := by
  have hk := h.continuous_speed
  have hw := h.continuous_w
  have hΩ := h.continuous_omega
  have hM := h.continuous_weight
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := ℓ)
    (fun x _ => (h.hasDerivAt_w x).sub ((h.hasDerivAt_omega x).const_mul ρ))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have h2 : ∀ x, k x * ((1 + ρ ^ 2) * Ω x ^ 2 - w x - w x ^ 2)
      - ρ * (M x - k x * (Ω x + 2 * (w x - ρ * Ω x) * Ω x))
      = k x * (Ω x ^ 2 - (w x - ρ * Ω x) ^ 2) - k x * (w x - ρ * Ω x) - ρ * M x := fun x => by
    ring
  simp only [h2, Pi.sub_apply, h.w_closed, h.omega_closed, sub_self] at h1
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), h.integral_radial,
    intervalIntegral.integral_const_mul] at h1
  linarith

/-- **The total angle is at most `ρ` times the duration.** -/
theorem angle_le (h : IsTurningCurve ρ ℓ k M w Ω) :
    ∫ x in 0..ℓ, k x * Ω x ≤ ρ * ∫ x in 0..ℓ, k x := by
  have hk := h.continuous_speed
  have hw := h.continuous_w
  have hΩ := h.continuous_omega
  have hρ := h.rho_pos
  have h1 := integral_nonneg_of_add_deriv (g := fun x => ρ * k x - k x * Ω x
      + (ρ⁻¹ + 2 * ρ) * (k x * (w x - ρ * Ω x))) (B := fun x => ρ * log (w x)) h.length_pos.le
    (by fun_prop) (fun x _ => ((h.hasDerivAt_w x).log (h.w_pos x).ne').const_mul ρ)
    (fun x _ => by
      have hw0 := h.w_pos x
      have hk0 := h.speed_pos x
      have h2 : 0 ≤ k x * (1 + ρ ^ 2) * (ρ * Ω x - w x) ^ 2 / (ρ * w x) := by positivity
      refine h2.trans_eq ?_
      field_simp
      ring) (by simp only [h.w_closed])
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, h.integral_radial] at h1
  linarith

/-- **The product inequality**: `Θ² ≤ ρ Λ A` if `ρ ≤ 1`, for any number of turns. -/
theorem sq_angle_le (h : IsTurningCurve ρ ℓ k M w Ω) (hρ1 : ρ ≤ 1) :
    (∫ x in 0..ℓ, k x * Ω x) ^ 2 ≤ ρ * (∫ x in 0..ℓ, M x) * ∫ x in 0..ℓ, k x := by
  have hk := h.continuous_speed
  have hw := h.continuous_w
  have hΩ := h.continuous_omega
  have hρ := h.rho_pos
  have hA0 := h.duration_pos
  have hΘ := h.angle_pos
  have hΛ := h.rho_mul_integral
  have hle := h.angle_le
  set A := ∫ x in 0..ℓ, k x
  set Θ := ∫ x in 0..ℓ, k x * Ω x
  have hs : 0 < Θ / (ρ * A) := by positivity
  obtain ⟨w₀, κ, h0, hκ, h1, h2, h3⟩ := exists_turn_parameters hρ hρ1 hs
    ((div_le_one (by positivity)).2 hle)
  have hc : Θ / (ρ * A) * ρ = Θ / A := by field_simp
  have key := integral_nonneg_of_add_deriv (g := fun x => k x * (Ω x ^ 2 - (w x - ρ * Ω x) ^ 2)
      - 2 * (Θ / A) * (k x * Ω x) + (Θ / A) ^ 2 * k x
      - (κ + 2 * (Θ / (ρ * A)) - 2 * w₀) * (k x * (w x - ρ * Ω x)))
    (B := fun x => turnValue ρ w₀ (w x) (w x / Ω x)) h.length_pos.le (by fun_prop)
    (fun x _ => ((((h.hasDerivAt_w x).log (h.w_pos x).ne').const_mul (ρ ^ 2 * w₀)).sub
      (h.hasDerivAt_w x)).add ((((h.hasDerivAt_w x).div (h.hasDerivAt_omega x)
        (h.omega_pos x).ne').const_sub ρ).const_mul ρ |>.mul
          ((hasDerivAt_excess h0 (h.w_pos x)).comp x (h.hasDerivAt_w x))) |>.div_const _)
    (fun x _ => by
      have hw0 := h.w_pos x
      have hk0 := h.speed_pos x
      have hΩ0 := h.omega_pos x
      have h4 := mul_nonneg (mul_pos hk0 hΩ0).le
        (turnCost_add_nonneg hρ h0 hκ h1 h2 h3 hw0 (div_pos hw0 hΩ0))
      have h5 : 0 ≤ ρ * excess w₀ (w x) * (w x * M x) / ((1 + ρ ^ 2) * Ω x ^ 2) := by
        have := excess_nonneg (w := w x) h0
        have := h.weight_nonneg x
        positivity
      refine (add_nonneg h4 h5).trans_eq ?_
      rw [turnCost, hc]
      simp only [turnValueDeriv, slopeQuad, Function.comp_apply, Pi.div_apply]
      generalize excess w₀ (w x) = G
      generalize max (w x - w₀) 0 = g
      generalize Θ / A = c
      generalize Θ / (ρ * A) = s
      field_simp
      ring) (by simp only [h.w_closed, h.omega_closed])
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h.integral_radial,
    ← hΛ] at key
  have h5 : (Θ / A) ^ 2 * A - 2 * (Θ / A) * Θ = -(Θ ^ 2 / A) := by
    field_simp
    ring
  rw [← div_le_iff₀ hA0]
  linarith

end IsTurningCurve

end PhysicsMath.Mathematics
