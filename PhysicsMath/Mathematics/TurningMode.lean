module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import PhysicsMath.Mathematics.PeriodicPositive
public import PhysicsMath.Mathematics.PeriodWinding
public import PhysicsMath.Mathematics.TurningCurve

/-!
# Periodic solutions of `u'' + u' = λ m u`

Let `k > 0` and `m > 0` be continuous functions with the period `ℓ`, and let the complex functions
`u` and `v` with the same period solve `u' = k v` and `v' = -s k v + λ k m u` with a real number
`s`; in the time `y` with `dy = k dx` this is `u'' + s u' = λ m u`. (The function `M` below stands
for `k m`.) If `λ ≠ 0`, the real part of `λ` is negative. If `s = 0`, the number `λ` is real. If
`s = 1` and `Im λ > 0`, then `u` has no zero and turns around the origin in the positive sense, and
its angular velocity and its radial rate form a curve of `TurningCurve.lean`. The case `s > 0` can
be reduced to this one, `s < 0` to `s > 0` by a reflection, and `Im λ < 0` to `Im λ > 0` by
conjugation. Pure mathematics; no physical assumption is used.

## Main definitions
- `IsPeriodicMode ℓ s k M lam u v`

## Main results
- `IsPeriodicMode.re_neg`: `Re λ < 0`
- `IsPeriodicMode.im_eq_zero`: `λ` is real if `s = 0`
- `IsPeriodicMode.normalize`: the reduction to `s = 1`
- `IsPeriodicMode.ne_zero_apply`: `u` has no zero if `Im λ > 0`
- `IsPeriodicMode.isTurningCurve`, `IsPeriodicMode.integral_angular`: the curve, and its total angle
- `IsPeriodicMode.exists_isTurningCurve`: **the curve for every `s` and every `λ` that is not real**
-/

@[expose] public section

open Complex Function MeasureTheory Set

namespace PhysicsMath.Mathematics

/-- **A periodic solution** of `u' = k v`, `v' = -s k v + λ M u` that does not vanish everywhere. -/
structure IsPeriodicMode (ℓ s : ℝ) (k M : ℝ → ℝ) (lam : ℂ) (u v : ℝ → ℂ) : Prop where
  length_pos : 0 < ℓ
  continuous_speed : Continuous k
  continuous_weight : Continuous M
  periodic_speed : Periodic k ℓ
  periodic_weight : Periodic M ℓ
  speed_pos : ∀ x, 0 < k x
  weight_pos : ∀ x, 0 < M x
  ne_zero : u ≠ 0
  periodic : Periodic u ℓ
  periodic_velocity : Periodic v ℓ
  hasDerivAt_u : ∀ x, HasDerivAt u (k x * v x) x
  hasDerivAt_v : ∀ x, HasDerivAt v (-(s * (k x * v x)) + lam * (M x * u x)) x

private theorem hasDerivAt_re {z : ℝ → ℂ} {z' : ℂ} {x : ℝ} (h : HasDerivAt z z' x) :
    HasDerivAt (fun y => (z y).re) z'.re x :=
  reCLM.hasFDerivAt.comp_hasDerivAt x h

private theorem hasDerivAt_im {z : ℝ → ℂ} {z' : ℂ} {x : ℝ} (h : HasDerivAt z z' x) :
    HasDerivAt (fun y => (z y).im) z'.im x :=
  imCLM.hasFDerivAt.comp_hasDerivAt x h

namespace IsPeriodicMode

variable {ℓ s : ℝ} {k M : ℝ → ℝ} {lam : ℂ} {u v : ℝ → ℂ}

theorem continuous_u (h : IsPeriodicMode ℓ s k M lam u v) : Continuous u :=
  continuous_iff_continuousAt.2 fun x => (h.hasDerivAt_u x).continuousAt

theorem continuous_v (h : IsPeriodicMode ℓ s k M lam u v) : Continuous v :=
  continuous_iff_continuousAt.2 fun x => (h.hasDerivAt_v x).continuousAt

theorem integral_speed_pos (h : IsPeriodicMode ℓ s k M lam u v) : 0 < ∫ x in 0..ℓ, k x :=
  intervalIntegral.intervalIntegral_pos_of_pos (h.continuous_speed.intervalIntegrable _ _)
    h.speed_pos h.length_pos

/-- **Every mode with a nonzero exponent decays.** -/
theorem re_neg (h : IsPeriodicMode ℓ s k M lam u v) (hlam : lam ≠ 0) : lam.re < 0 := by
  by_contra! hre
  have hd : ∀ x, HasDerivAt (fun x => (u x).re * (v x).re + (u x).im * (v x).im
      + s * (((u x).re ^ 2 + (u x).im ^ 2) / 2))
      (k x * normSq (v x) + lam.re * (M x * normSq (u x))) x := fun x => by
    have h1 := hasDerivAt_re (h.hasDerivAt_u x)
    have h2 := hasDerivAt_im (h.hasDerivAt_u x)
    have h3 := hasDerivAt_re (h.hasDerivAt_v x)
    have h4 := hasDerivAt_im (h.hasDerivAt_v x)
    refine (((h1.mul h3).add (h2.mul h4)).add 
      ((((h1.pow 2).add (h2.pow 2)).div_const 2).const_mul s)).congr_deriv ?_
    simp only [normSq_apply, add_re, neg_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      add_im, neg_im, mul_im, add_zero, Nat.cast_ofNat]
    ring
  have h0 := periodic_deriv_eq_zero h.length_pos hd
    (fun x => by simp only [h.periodic x, h.periodic_velocity x]) fun x =>
      add_nonneg (mul_nonneg (h.speed_pos x).le (normSq_nonneg _))
        (mul_nonneg hre (mul_nonneg (h.weight_pos x).le (normSq_nonneg _)))
  have hv : v = fun _ => 0 := funext fun x => by
    have h1 := mul_nonneg hre (mul_nonneg (h.weight_pos x).le (normSq_nonneg (u x)))
    have h2 := mul_nonneg (h.speed_pos x).le (normSq_nonneg (v x))
    have h3 : k x * normSq (v x) = 0 := by linarith [h0 x]
    exact normSq_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (h.speed_pos x).ne')
  refine h.ne_zero (funext fun x => ?_)
  have h1 := (h.hasDerivAt_v x).unique (hv ▸ hasDerivAt_const x 0)
  simp only [hv, mul_zero, neg_zero, zero_add] at h1
  exact (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hlam)).resolve_left
    (ofReal_ne_zero.2 (h.weight_pos x).ne')

/-- **Without a drift the exponent is real.** -/
theorem im_eq_zero (h : IsPeriodicMode ℓ 0 k M lam u v) : lam.im = 0 := by
  have hd : ∀ x, HasDerivAt (fun x => lam.im * ((u x).re * (v x).im - (u x).im * (v x).re))
      (lam.im ^ 2 * (M x * normSq (u x))) x := fun x => by
    have h1 := hasDerivAt_re (h.hasDerivAt_u x)
    have h2 := hasDerivAt_im (h.hasDerivAt_u x)
    have h3 := hasDerivAt_re (h.hasDerivAt_v x)
    have h4 := hasDerivAt_im (h.hasDerivAt_v x)
    refine (((h1.mul h4).sub (h2.mul h3)).const_mul lam.im).congr_deriv ?_
    simp only [normSq_apply, add_re, neg_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      add_im, neg_im, mul_im, add_zero]
    ring
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h.ne_zero
  have h0 := periodic_deriv_eq_zero h.length_pos hd
    (fun x => by simp only [h.periodic x, h.periodic_velocity x]) (fun x =>
      mul_nonneg (sq_nonneg _) (mul_nonneg (h.weight_pos x).le (normSq_nonneg _))) x
  exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h0).resolve_right
    (mul_ne_zero (h.weight_pos x).ne' (normSq_eq_zero.not.2 hx)))

/-- The reduction to `s = 1`. -/
theorem normalize (h : IsPeriodicMode ℓ s k M lam u v) (hs : 0 < s) :
    IsPeriodicMode ℓ 1 (fun x => s * k x) (fun x => M x / s) lam u (fun x => v x / s) where
  length_pos := h.length_pos
  continuous_speed := continuous_const.mul h.continuous_speed
  continuous_weight := h.continuous_weight.div_const s
  periodic_speed x := by simp only [h.periodic_speed x]
  periodic_weight x := by simp only [h.periodic_weight x]
  speed_pos x := mul_pos hs (h.speed_pos x)
  weight_pos x := div_pos (h.weight_pos x) hs
  ne_zero := h.ne_zero
  periodic := h.periodic
  periodic_velocity x := by simp only [h.periodic_velocity x]
  hasDerivAt_u x := (h.hasDerivAt_u x).congr_deriv (by
    have : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
    push_cast
    field_simp)
  hasDerivAt_v x := ((h.hasDerivAt_v x).div_const (s : ℂ)).congr_deriv (by
    have : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
    push_cast
    field_simp)

/-- The angular momentum `Im (ū v)` of an oscillating mode is positive. -/
theorem angular_pos (h : IsPeriodicMode ℓ 1 k M lam u v) (him : 0 < lam.im) (x : ℝ) :
    0 < (u x).re * (v x).im - (u x).im * (v x).re := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h.ne_zero
  refine periodic_pos_of_hasDerivAt (G := fun x => (u x).re * (v x).im - (u x).im * (v x).re)
    (h := fun x => lam.im * (M x * normSq (u x))) h.length_pos h.continuous_speed h.periodic_speed
    h.integral_speed_pos (fun x => ?_)
    (fun x => by simp only [h.periodic x, h.periodic_velocity x])
    (fun x => mul_nonneg him.le (mul_nonneg (h.weight_pos x).le (normSq_nonneg _)))
    (mul_ne_zero him.ne' (mul_ne_zero (h.weight_pos x₀).ne' (normSq_eq_zero.not.2 hx₀))) x
  have h1 := hasDerivAt_re (h.hasDerivAt_u x)
  have h2 := hasDerivAt_im (h.hasDerivAt_u x)
  have h3 := hasDerivAt_re (h.hasDerivAt_v x)
  have h4 := hasDerivAt_im (h.hasDerivAt_v x)
  refine ((h1.mul h4).sub (h2.mul h3)).congr_deriv ?_
  simp only [normSq_apply, add_re, neg_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
    add_im, neg_im, mul_im, add_zero]
  ring

/-- **An oscillating mode has no zero.** -/
theorem ne_zero_apply (h : IsPeriodicMode ℓ 1 k M lam u v) (him : 0 < lam.im) (x : ℝ) :
    u x ≠ 0 := fun h0 => by
  have := h.angular_pos him x
  simp [h0] at this

/-- The quotient `v/u` of an oscillating mode lies in the upper half-plane. -/
theorem im_quotient_pos (h : IsPeriodicMode ℓ 1 k M lam u v) (him : 0 < lam.im) (x : ℝ) :
    0 < (v x / u x).im := by
  rw [div_im, ← sub_div]
  exact div_pos (by linarith [h.angular_pos him x]) (normSq_pos.2 (h.ne_zero_apply him x))

/-- The logarithmic derivative of an oscillating mode in the time `y`, and its equation. -/
theorem hasDerivAt_quotient (h : IsPeriodicMode ℓ 1 k M lam u v) (him : 0 < lam.im)
    (x : ℝ) : HasDerivAt (fun x => v x / u x)
      (-(k x * (v x / u x + (v x / u x) ^ 2)) + lam * M x) x := by
  have h0 := h.ne_zero_apply him x
  refine ((h.hasDerivAt_v x).div (h.hasDerivAt_u x) h0).congr_deriv ?_
  rw [ofReal_one]
  field_simp
  ring

private theorem continuous_quotient (h : IsPeriodicMode ℓ 1 k M lam u v) (him : 0 < lam.im) :
    Continuous fun x => v x / u x :=
  h.continuous_v.div h.continuous_u (h.ne_zero_apply him)

private theorem integral_quotient (h : IsPeriodicMode ℓ 1 k M lam u v) (him : 0 < lam.im) :
    ∫ x in 0..ℓ, (k x : ℂ) * (v x / u x) = periodWinding ℓ u * (2 * Real.pi * I) :=
  integral_logDeriv_eq ((continuous_ofReal.comp h.continuous_speed).mul (h.continuous_quotient him))
    (fun x => (h.hasDerivAt_u x).congr_deriv (by
      have := h.ne_zero_apply him x
      field_simp)) h.periodic (h.ne_zero_apply him)

/-- The angle of the mode grows by `2π` times its winding number in one period. -/
theorem integral_angular (h : IsPeriodicMode ℓ 1 k M lam u v) (him : 0 < lam.im) :
    ∫ x in 0..ℓ, k x * (v x / u x).im = 2 * Real.pi * periodWinding ℓ u := by
  have hc : Continuous fun x => (k x : ℂ) * (v x / u x) :=
    (continuous_ofReal.comp h.continuous_speed).mul (h.continuous_quotient him)
  have h1 := imCLM.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 ℓ)
  rw [h.integral_quotient him] at h1
  simpa [mul_comm] using h1

/-- The distance of the mode from the origin returns to its initial value. -/
private theorem integral_radial (h : IsPeriodicMode ℓ 1 k M lam u v) (him : 0 < lam.im) :
    ∫ x in 0..ℓ, k x * (v x / u x).re = 0 := by
  have hc : Continuous fun x => (k x : ℂ) * (v x / u x) :=
    (continuous_ofReal.comp h.continuous_speed).mul (h.continuous_quotient him)
  have h1 := reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 ℓ)
  rw [h.integral_quotient him] at h1
  simpa using h1

/-- **The angular velocity and the radial rate of an oscillating mode form a curve that turns around
the origin.** -/
theorem isTurningCurve (h : IsPeriodicMode ℓ 1 k M lam u v) (him : 0 < lam.im) :
    IsTurningCurve (-lam.re / lam.im) ℓ k (fun x => lam.im * M x)
      (fun x => (v x / u x).re + -lam.re / lam.im * (v x / u x).im) (fun x => (v x / u x).im) := by
  have hρ : 0 < -lam.re / lam.im :=
    div_pos (neg_pos.2 (h.re_neg fun h0 => by simp [h0] at him)) him
  set ρ := -lam.re / lam.im with hρdef
  have hre : lam.re = -ρ * lam.im := by rw [hρdef]; field_simp
  have hk := h.continuous_speed
  have hz := h.continuous_quotient him
  have hzre : Continuous fun x => (v x / u x).re := continuous_re.comp hz
  have hzim : Continuous fun x => (v x / u x).im := continuous_im.comp hz
  have hΩ := h.im_quotient_pos him
  have hq := fun x => h.hasDerivAt_quotient him x
  have hdw : ∀ x, HasDerivAt (fun x => (v x / u x).re + ρ * (v x / u x).im)
      (k x * ((1 + ρ ^ 2) * (v x / u x).im ^ 2 - ((v x / u x).re + ρ * (v x / u x).im)
        - ((v x / u x).re + ρ * (v x / u x).im) ^ 2)) x := fun x => by
    refine ((hasDerivAt_re (hq x)).add ((hasDerivAt_im (hq x)).const_mul ρ)).congr_deriv ?_
    generalize v x / u x = z
    simp only [add_re, neg_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, pow_two,
      add_im, neg_im, mul_im, add_zero, mul_zero, hre]
    ring
  have hperz : Periodic (fun x => v x / u x) ℓ := fun x => by
    simp only [h.periodic x, h.periodic_velocity x]
  have hw : ∀ x, 0 < (v x / u x).re + ρ * (v x / u x).im := by
    have hint : 0 < ∫ x in 0..ℓ, k x * (1 + ((v x / u x).re + ρ * (v x / u x).im)) := by
      have e : ∀ x, k x * (1 + ((v x / u x).re + ρ * (v x / u x).im))
          = k x * (v x / u x).re + k x * (1 + ρ * (v x / u x).im) := fun x => by ring
      simp only [e]
      rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), h.integral_radial him, zero_add]
      refine intervalIntegral.intervalIntegral_pos_of_pos
        (Continuous.intervalIntegrable (by fun_prop) _ _) (fun x => ?_) h.length_pos
      have := hΩ x
      have := h.speed_pos x
      positivity
    refine fun x => periodic_pos_of_hasDerivAt
      (h := fun x => k x * ((1 + ρ ^ 2) * (v x / u x).im ^ 2)) h.length_pos (by fun_prop)
      (fun x => by simp only [h.periodic x, h.periodic_velocity x, h.periodic_speed x]) hint
      (fun x => (hdw x).congr_deriv (by ring))
      (fun x => by simp only [h.periodic x, h.periodic_velocity x])
      (fun x => ?_) (x₀ := 0) ?_ x
    · have := h.speed_pos x
      positivity
    · have := h.speed_pos 0
      have := hΩ 0
      positivity
  exact
    { rho_pos := hρ
      length_pos := h.length_pos
      continuous_speed := hk
      continuous_weight := continuous_const.mul h.continuous_weight
      speed_pos := h.speed_pos
      weight_nonneg := fun x => (mul_pos him (h.weight_pos x)).le
      w_pos := hw
      omega_pos := hΩ
      hasDerivAt_w := hdw
      hasDerivAt_omega := fun x => by
        refine (hasDerivAt_im (hq x)).congr_deriv ?_
        generalize v x / u x = z
        simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, pow_two, add_im, neg_im, mul_im,
          add_zero, mul_zero]
        ring
      w_closed := by simp only [hperz.eq]
      omega_closed := by simp only [hperz.eq]
      integral_radial := by
        simpa only [add_sub_cancel_right] using h.integral_radial him }

/-- The reflection `x ↦ -x` changes the sign of `s`. -/
theorem reflect (h : IsPeriodicMode ℓ s k M lam u v) :
    IsPeriodicMode ℓ (-s) (fun x => k (-x)) (fun x => M (-x)) lam (fun x => u (-x))
      (fun x => -v (-x)) where
  length_pos := h.length_pos
  continuous_speed := h.continuous_speed.comp continuous_neg
  continuous_weight := h.continuous_weight.comp continuous_neg
  periodic_speed := periodic_comp_neg h.periodic_speed
  periodic_weight := periodic_comp_neg h.periodic_weight
  speed_pos _ := h.speed_pos _
  weight_pos _ := h.weight_pos _
  ne_zero h0 := h.ne_zero (funext fun x => by simpa using congrFun h0 (-x))
  periodic := periodic_comp_neg h.periodic
  periodic_velocity x := congrArg Neg.neg (periodic_comp_neg h.periodic_velocity x)
  hasDerivAt_u x := ((h.hasDerivAt_u (-x)).scomp x (hasDerivAt_neg x)).congr_deriv (by
    rw [neg_one_smul, mul_neg])
  hasDerivAt_v x := ((h.hasDerivAt_v (-x)).scomp x (hasDerivAt_neg x)).neg.congr_deriv (by
    rw [neg_one_smul, neg_neg]
    push_cast
    ring)

/-- The complex conjugate of a mode. -/
theorem conj (h : IsPeriodicMode ℓ s k M lam u v) :
    IsPeriodicMode ℓ s k M (starRingEnd ℂ lam) (fun x => starRingEnd ℂ (u x))
      (fun x => starRingEnd ℂ (v x)) where
  length_pos := h.length_pos
  continuous_speed := h.continuous_speed
  continuous_weight := h.continuous_weight
  periodic_speed := h.periodic_speed
  periodic_weight := h.periodic_weight
  speed_pos := h.speed_pos
  weight_pos := h.weight_pos
  ne_zero h0 := h.ne_zero (funext fun x => (map_eq_zero _).1 (congrFun h0 x))
  periodic x := congrArg _ (h.periodic x)
  periodic_velocity x := congrArg _ (h.periodic_velocity x)
  hasDerivAt_u x := (h.hasDerivAt_u x).star.congr_deriv (by simp)
  hasDerivAt_v x := (h.hasDerivAt_v x).star.congr_deriv (by simp)

/-- **The curve of an oscillating mode**, for every `s` and every `λ` that is not real. -/
theorem exists_isTurningCurve (h : IsPeriodicMode ℓ s k M lam u v) (him : lam.im ≠ 0) :
    s ≠ 0 ∧ (∀ x, u x ≠ 0) ∧ ∃ k' M' w Ω, IsTurningCurve (-lam.re / |lam.im|) ℓ k' M' w Ω
      ∧ ∫ x in 0..ℓ, k' x * Ω x = 2 * Real.pi * |(periodWinding ℓ u : ℝ)|
      ∧ ∫ x in 0..ℓ, M' x = |lam.im| * (∫ x in 0..ℓ, M x) / |s|
      ∧ ∫ x in 0..ℓ, k' x = |s| * ∫ x in 0..ℓ, k x := by
  have hs : s ≠ 0 := fun h0 => him (h0 ▸ h).im_eq_zero
  refine ⟨hs, ?_⟩
  have h1 : ∀ {s : ℝ} {k M : ℝ → ℝ} {lam : ℂ} {u v : ℝ → ℂ}, IsPeriodicMode ℓ s k M lam u v →
      0 < s → 0 < lam.im → (∀ x, u x ≠ 0) ∧ ∃ k' M' w Ω,
        IsTurningCurve (-lam.re / |lam.im|) ℓ k' M' w Ω
        ∧ ∫ x in 0..ℓ, k' x * Ω x = 2 * Real.pi * |(periodWinding ℓ u : ℝ)|
        ∧ ∫ x in 0..ℓ, M' x = |lam.im| * (∫ x in 0..ℓ, M x) / |s|
        ∧ ∫ x in 0..ℓ, k' x = |s| * ∫ x in 0..ℓ, k x := fun {s k M lam u v} h hs him => by
    have hc := (h.normalize hs).isTurningCurve him
    have ha := (h.normalize hs).integral_angular him
    have hW : 0 ≤ (periodWinding ℓ u : ℝ) := by
      have := ha ▸ hc.angle_pos
      exact (pos_of_mul_pos_right this (by positivity)).le
    refine ⟨(h.normalize hs).ne_zero_apply him, _, _, _, _, (abs_of_pos him).symm ▸ hc, ?_, ?_, ?_⟩
    · rw [ha, abs_of_nonneg hW]
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div, abs_of_pos him,
        abs_of_pos hs, mul_div_assoc]
    · rw [intervalIntegral.integral_const_mul, abs_of_pos hs]
  have h2 : ∀ {s : ℝ} {k M : ℝ → ℝ} {u v : ℝ → ℂ}, IsPeriodicMode ℓ s k M lam u v →
      0 < s → (∀ x, u x ≠ 0) ∧ ∃ k' M' w Ω,
        IsTurningCurve (-lam.re / |lam.im|) ℓ k' M' w Ω
        ∧ ∫ x in 0..ℓ, k' x * Ω x = 2 * Real.pi * |(periodWinding ℓ u : ℝ)|
        ∧ ∫ x in 0..ℓ, M' x = |lam.im| * (∫ x in 0..ℓ, M x) / |s|
        ∧ ∫ x in 0..ℓ, k' x = |s| * ∫ x in 0..ℓ, k x := fun {s k M u v} h hs => by
    rcases him.lt_or_gt with h0 | h0
    · obtain ⟨hz, h3⟩ := h1 h.conj hs (by rwa [conj_im, neg_pos])
      have hz' : ∀ x, u x ≠ 0 := fun x => (map_ne_zero _).1 (hz x)
      rw [periodWinding_conj h.continuous_u h.periodic hz'] at h3
      simp only [conj_re, conj_im, abs_neg, Int.cast_neg] at h3
      exact ⟨hz', h3⟩
    · exact h1 h hs h0
  rcases hs.lt_or_gt with h0 | h0
  · obtain ⟨hz, h3⟩ := h2 h.reflect (neg_pos.2 h0)
    have hz' : ∀ x, u x ≠ 0 := fun x => by simpa using hz (-x)
    rw [periodWinding_comp_neg h.continuous_u h.periodic hz',
      integral_period_comp_neg h.periodic_speed, integral_period_comp_neg h.periodic_weight] at h3
    simp only [abs_neg, Int.cast_neg] at h3
    exact ⟨hz', h3⟩
  · exact h2 h h0

end IsPeriodicMode

end PhysicsMath.Mathematics
