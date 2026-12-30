module

public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import PhysicsMath.Mathematics.HorizontalLineIntegrals

/-!
# The Unruh effect

In units `ħ = c = 1`, a massless field in the vacuum has the Wightman function
`-1/(4π² (Δt² - Δx²))`, regularized by `Δt → Δt - iε`. On the worldline with constant proper
acceleration `a`, `t = sinh(aτ)/a`, `x = cosh(aτ)/a`, it is the function
`W(z) = -(a²/16π²)/sinh²(a z/2)` of the proper time difference. The regularization is taken in the
proper time, `z = τ - iε`, which gives the same distribution as `ε → 0`; this limit is not proved
here.

`W` has the period `2π i/a` in imaginary time (the condition of Kubo, Martin and Schwinger), and the
response of a detector,

`∫ e^{-iω(τ - iε)} W(τ - iε) dτ = (ω/2π) / (e^{2πω/a} - 1)`,

is Planck's law with the temperature `T = a/(2π)`: the response function of the uniformly
accelerated detector is that of a detector in a heat bath of this temperature.

## Physical assumptions
- The Wightman function of the massless field in the vacuum of flat spacetime is an input, as is
  that a detector measures its Fourier transform along its worldline.

## Main definitions
- `vacuumWightman`, `acceleratedTime`, `acceleratedPosition`, `acceleratedWightman`

## Main results
- `hasDerivAt_acceleratedTime`, `hasDerivAt_acceleratedPosition`, `accelerated_normalization`
- `vacuumWightman_accelerated`
- `acceleratedWightman_periodic`
- `integral_acceleratedWightman`: **Unruh's thermal spectrum**

## Not covered
The quantization of the field and the model of the detector.

## References
- W. G. Unruh, *Notes on black-hole evaporation*, Phys. Rev. D 14, 870 (1976)
-/

@[expose] public section

open scoped Topology Real
open Filter Set MeasureTheory Complex PhysicsMath.Mathematics

namespace PhysicsMath.Relativity.BlackHoles

/-- The Wightman function `-1/(4π² (Δt² - Δx²))` of a massless field in the vacuum, continued to
complex arguments. -/
noncomputable def vacuumWightman (Δt Δx : ℂ) : ℂ := -(4 * π ^ 2 * (Δt ^ 2 - Δx ^ 2))⁻¹

/-- The time `t = sinh(aτ)/a` on the worldline with constant acceleration `a`. -/
noncomputable def acceleratedTime (a : ℝ) (τ : ℂ) : ℂ := sinh (a * τ) / a

/-- The position `x = cosh(aτ)/a` on the worldline with constant acceleration `a`. -/
noncomputable def acceleratedPosition (a : ℝ) (τ : ℂ) : ℂ := cosh (a * τ) / a

/-- The Wightman function on the accelerated worldline, `-(a²/16π²)/sinh²(a z/2)`. -/
noncomputable def acceleratedWightman (a : ℝ) (z : ℂ) : ℂ :=
  -(a ^ 2 / (16 * π ^ 2)) / sinh (a * z / 2) ^ 2

variable {a ω ε : ℝ}

/-- `dt/dτ = cosh(aτ)`. -/
theorem hasDerivAt_acceleratedTime (ha : a ≠ 0) (τ : ℂ) :
    HasDerivAt (acceleratedTime a) (cosh (a * τ)) τ := by
  refine (((hasDerivAt_id τ).const_mul (a : ℂ)).csinh.div_const (a : ℂ)).congr_deriv ?_
  have : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha
  simp only [id_eq]
  field_simp

/-- `dx/dτ = sinh(aτ)`. -/
theorem hasDerivAt_acceleratedPosition (ha : a ≠ 0) (τ : ℂ) :
    HasDerivAt (acceleratedPosition a) (sinh (a * τ)) τ := by
  refine (((hasDerivAt_id τ).const_mul (a : ℂ)).ccosh.div_const (a : ℂ)).congr_deriv ?_
  have : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha
  simp only [id_eq]
  field_simp

/-- `τ` is the proper time, `t'² - x'² = 1`, and the acceleration `(t'', x'')` has the constant
magnitude `a`: `t''² - x''² = -a²`. -/
theorem accelerated_normalization (a : ℝ) (τ : ℂ) :
    cosh (a * τ) ^ 2 - sinh (a * τ) ^ 2 = 1
      ∧ (a * sinh (a * τ)) ^ 2 - (a * cosh (a * τ)) ^ 2 = -(a : ℂ) ^ 2 := by
  refine ⟨cosh_sq_sub_sinh_sq _, ?_⟩
  linear_combination (-(a : ℂ) ^ 2) * cosh_sq_sub_sinh_sq (a * τ)

/-- **The vacuum seen along the accelerated worldline**: the Wightman function of two of its events
depends only on the difference of their proper times. -/
theorem vacuumWightman_accelerated (ha : a ≠ 0) (τ₁ τ₂ : ℂ) :
    vacuumWightman (acceleratedTime a τ₁ - acceleratedTime a τ₂)
        (acceleratedPosition a τ₁ - acceleratedPosition a τ₂)
      = acceleratedWightman a (τ₁ - τ₂) := by
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha
  have key : (sinh (a * τ₁) - sinh (a * τ₂)) ^ 2 - (cosh (a * τ₁) - cosh (a * τ₂)) ^ 2
      = 4 * sinh (a * (τ₁ - τ₂) / 2) ^ 2 := by
    have h : cosh (a * τ₁ - a * τ₂) = 1 + 2 * sinh (a * (τ₁ - τ₂) / 2) ^ 2 := by
      have e : (a : ℂ) * τ₁ - a * τ₂ = 2 * (a * (τ₁ - τ₂) / 2) := by ring
      rw [e, cosh_two_mul, cosh_sq]
      ring
    rw [cosh_sub] at h
    linear_combination 2 * h - cosh_sq_sub_sinh_sq (a * τ₁) - cosh_sq_sub_sinh_sq (a * τ₂)
  have e : (acceleratedTime a τ₁ - acceleratedTime a τ₂) ^ 2
        - (acceleratedPosition a τ₁ - acceleratedPosition a τ₂) ^ 2
      = 4 * sinh (a * (τ₁ - τ₂) / 2) ^ 2 / a ^ 2 := by
    rw [← key, acceleratedTime, acceleratedTime, acceleratedPosition, acceleratedPosition]
    ring
  rw [vacuumWightman, acceleratedWightman, e]
  rcases eq_or_ne (sinh (a * (τ₁ - τ₂) / 2)) 0 with h | h
  · simp [h]
  · have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    field_simp
    ring

/-- **Periodicity in imaginary time**, with the period `2π/a` (the KMS condition of the temperature
`a/2π`). -/
theorem acceleratedWightman_periodic (ha : a ≠ 0) :
    Function.Periodic (acceleratedWightman a) (2 * π * I / a) := fun z => by
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha
  have e : (a : ℂ) * (z + 2 * π * I / a) / 2 = a * z / 2 + π * I := by
    field_simp
  have h : sinh (a * z / 2 + π * I) = -sinh (a * z / 2) := by
    rw [sinh_add, cosh_mul_I, sinh_mul_I, Complex.cos_pi, Complex.sin_pi]
    ring
  rw [acceleratedWightman, acceleratedWightman, e, h, neg_sq]

/-! ### The Fourier transform -/

/-- The integrand `e^{-iωz} W(z)` of the response of a detector. -/
private noncomputable def response (a ω : ℝ) (z : ℂ) : ℂ :=
  exp (-(I * ω * z)) * acceleratedWightman a z

private theorem norm_sinh_sq (z : ℂ) :
    ‖sinh z‖ ^ 2 = Real.sinh z.re ^ 2 + Real.sin z.im ^ 2 := by
  have h : sinh z = (Real.sinh z.re * Real.cos z.im : ℝ)
      + (Real.cosh z.re * Real.sin z.im : ℝ) * I := by
    conv_lhs => rw [← re_add_im z]
    rw [sinh_add, cosh_mul_I, sinh_mul_I]
    push_cast
    ring
  rw [h, Complex.sq_norm, normSq_add_mul_I]
  linear_combination Real.sinh z.re ^ 2 * Real.sin_sq_add_cos_sq z.im
    + Real.sin z.im ^ 2 * Real.cosh_sq z.re

/-- `sinh w ≠ 0` for `0 < |Im w| < π`. -/
private theorem sinh_ne_zero_of_im {w : ℂ} (h1 : w.im ≠ 0) (h2 : |w.im| < π) : sinh w ≠ 0 := by
  intro h
  have h3 := norm_sinh_sq w
  rw [h, norm_zero] at h3
  have h4 : Real.sin w.im ≠ 0 := fun h0 =>
    h1 ((Real.sin_eq_zero_iff_of_lt_of_lt (abs_lt.1 h2).1 (abs_lt.1 h2).2).1 h0)
  have h5 := pow_two_pos_of_ne_zero h4
  nlinarith [sq_nonneg (Real.sinh w.re)]

private theorem im_half (a : ℝ) (z : ℂ) : ((a : ℂ) * z / 2).im = a * z.im / 2 := by
  simp

private theorem differentiableAt_response {z : ℂ} (h : sinh (a * z / 2) ≠ 0) :
    DifferentiableAt ℂ (response a ω) z := by
  unfold response acceleratedWightman
  exact (by fun_prop : DifferentiableAt ℂ (fun z => exp (-(I * ω * z))) z).mul
    ((differentiableAt_const _).div (by fun_prop) (pow_ne_zero 2 h))

private theorem norm_response (z : ℂ) :
    ‖response a ω z‖ = Real.exp (ω * z.im) * (a ^ 2 / (16 * π ^ 2))
      / ‖sinh (a * z / 2)‖ ^ 2 := by
  have h1 : (-(I * ω * z)).re = ω * z.im := by simp
  have h2 : ‖-((a : ℂ) ^ 2 / (16 * π ^ 2))‖ = a ^ 2 / (16 * π ^ 2) := by
    rw [norm_neg, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg Real.pi_pos.le, sq_abs]
    norm_num
  rw [response, acceleratedWightman, norm_mul, norm_exp, h1, norm_div, norm_pow, h2,
    ← mul_div_assoc]

/-- On a horizontal line that avoids the poles the integrand is integrable. -/
private theorem integrable_response (ha : 0 < a) {y : ℝ} (hy : Real.sin (a * y / 2) ≠ 0) :
    Integrable fun x : ℝ => response a ω (x + y * I) := by
  have him : ∀ x : ℝ, ((a : ℂ) * (x + y * I) / 2).im = a * y / 2 := fun x => by
    rw [im_half]
    simp
  have hre : ∀ x : ℝ, ((a : ℂ) * (x + y * I) / 2).re = a / 2 * x := fun x => by
    simp
    ring
  have hsq := pow_two_pos_of_ne_zero hy
  have hlow : ∀ x : ℝ, Real.sin (a * y / 2) ^ 2 * (1 + (a / 2 * x) ^ 2)
      ≤ ‖sinh (a * (x + y * I) / 2)‖ ^ 2 := fun x => by
    rw [norm_sinh_sq, him, hre]
    have h1 : |a / 2 * x| ≤ |Real.sinh (a / 2 * x)| := by
      rw [Real.abs_sinh]
      exact Real.self_le_sinh_iff.2 (abs_nonneg _)
    have h2 := sq_le_sq.2 h1
    have h3 := Real.sin_sq_le_one (a * y / 2)
    nlinarith [mul_le_of_le_one_left (sq_nonneg (Real.sinh (a / 2 * x))) h3,
      mul_le_mul_of_nonneg_left h2 hsq.le]
  have hne : ∀ x : ℝ, sinh (a * (x + y * I) / 2) ≠ 0 := fun x h => by
    have h1 := hlow x
    rw [h, norm_zero] at h1
    nlinarith [mul_pos hsq (show 0 < 1 + (a / 2 * x) ^ 2 by positivity)]
  have hc : Continuous fun x : ℝ => response a ω (x + y * I) :=
    continuous_iff_continuousAt.2 fun x =>
      ContinuousAt.comp (g := response a ω) (f := fun t : ℝ => (t : ℂ) + y * I)
        (differentiableAt_response (hne x)).continuousAt (by fun_prop)
  have hg := (integrable_inv_one_add_sq.comp_mul_left' (R := a / 2) (by positivity)).const_mul
    (Real.exp (ω * y) * (a ^ 2 / (16 * π ^ 2)) / Real.sin (a * y / 2) ^ 2)
  refine hg.mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have e : ((x : ℂ) + y * I).im = y := by simp
  rw [norm_response, e, ← div_eq_mul_inv, div_div]
  exact div_le_div_of_nonneg_left (by positivity) (mul_pos hsq (by positivity)) (hlow x)

/-- The integrals over the vertical sides of long rectangles vanish. -/
private theorem tendsto_vertical (ha : 0 < a) (y₁ y₂ : ℝ) {s : ℝ → ℝ} (hs : ∀ R, |s R| = |R|) :
    Tendsto (fun R : ℝ => ∫ y in y₁..y₂, response a ω (s R + y * I)) atTop (𝓝 0) := by
  set M := max |y₁| |y₂| with hM
  set K := Real.exp (|ω| * M) * (a ^ 2 / (16 * π ^ 2)) with hK
  have hbound : ∀ᶠ R : ℝ in atTop, ‖∫ y in y₁..y₂, response a ω (s R + y * I)‖
      ≤ K / (a / 2 * R) ^ 2 * |y₂ - y₁| := by
    filter_upwards [eventually_gt_atTop 0] with R hR
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
    have hyM : |y| ≤ M := by
      rcases mem_uIoc.1 hy with h | h
      · exact abs_le_max_abs_abs h.1.le h.2
      · rw [hM, max_comm]
        exact abs_le_max_abs_abs h.1.le h.2
    have e1 : ((s R : ℂ) + y * I).im = y := by simp
    have e2 : ((a : ℂ) * (s R + y * I) / 2).re = a / 2 * s R := by
      simp
      ring
    have h1 : (a / 2 * R) ^ 2 ≤ ‖sinh (a * (s R + y * I) / 2)‖ ^ 2 := by
      rw [norm_sinh_sq, e2]
      have h2 : |a / 2 * R| ≤ |Real.sinh (a / 2 * s R)| := by
        rw [Real.abs_sinh, abs_mul, abs_mul, hs]
        exact Real.self_le_sinh_iff.2 (by positivity)
      exact (sq_le_sq.2 h2).trans (le_add_of_nonneg_right (sq_nonneg _))
    rw [norm_response, e1]
    refine div_le_div₀ (by positivity) ?_ (by positivity) h1
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hyM (abs_nonneg _)
  refine squeeze_zero_norm' hbound ?_
  have h : Tendsto (fun R : ℝ => (a / 2 * R) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp (tendsto_id.const_mul_atTop (by positivity))
  simpa using ((tendsto_const_nhds (x := K)).div_atTop h).mul_const |y₂ - y₁|

/-- The integral of `e^{-iωz} W(z)` along the line `Im z = y`. -/
private noncomputable def lineIntegral (a ω y : ℝ) : ℂ := ∫ x : ℝ, response a ω (x + y * I)

private theorem sin_ne_zero_of_strip (ha : 0 < a) {y : ℝ} (h1 : -(2 * π / a) < y) (h2 : y < 0) :
    Real.sin (a * y / 2) ≠ 0 := by
  have h3 : -π < a * y / 2 := by
    rw [neg_lt, lt_div_iff₀ ha] at h1
    linarith
  exact (Real.sin_neg_of_neg_of_neg_pi_lt
    (by linarith [mul_neg_of_pos_of_neg ha h2]) h3).ne

/-- Between the poles at `0` and `-2πi/a` the integral does not depend on the line. -/
private theorem lineIntegral_eq (ha : 0 < a) {y₁ y₂ : ℝ} (h1 : -(2 * π / a) < y₁) (h2 : y₁ < 0)
    (h3 : -(2 * π / a) < y₂) (h4 : y₂ < 0) : lineIntegral a ω y₁ = lineIntegral a ω y₂ := by
  refine integral_horizontal_eq_of_differentiableOn (fun z hz => ?_)
    (integrable_response ha (sin_ne_zero_of_strip ha h1 h2))
    (integrable_response ha (sin_ne_zero_of_strip ha h3 h4))
    (tendsto_vertical ha y₁ y₂ (s := fun R => R) fun _ => rfl)
    (tendsto_vertical ha y₁ y₂ (s := fun R => -R) abs_neg)
  have hz1 : -(2 * π / a) < z.im := (lt_min h1 h3).trans_le hz.1
  have hz2 : z.im < 0 := hz.2.trans_lt (max_lt h2 h4)
  refine (differentiableAt_response (sinh_ne_zero_of_im ?_ ?_)).differentiableWithinAt
  · rw [im_half]
    exact (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha hz2) two_pos).ne
  · rw [im_half, abs_of_neg (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha hz2) two_pos)]
    rw [neg_lt, lt_div_iff₀ ha] at hz1
    linarith

/-- The shift of the line by the period `2π/a` multiplies the integral by `e^{-2πω/a}`. -/
private theorem lineIntegral_sub_period (ha : 0 < a) (y : ℝ) :
    lineIntegral a ω (y - 2 * π / a) = Real.exp (-(2 * π * ω / a)) * lineIntegral a ω y := by
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  rw [lineIntegral, lineIntegral, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have e : (x : ℂ) + (y - 2 * π / a : ℝ) * I = (x + y * I) - 2 * π * I / a := by
    push_cast
    ring
  have he : -(I * ω * ((x + y * I) - 2 * π * I / a))
      = ((-(2 * π * ω / a) : ℝ) : ℂ) + -(I * ω * (x + y * I)) := by
    push_cast
    field_simp
    linear_combination (2 * (ω : ℂ) * π) * I_sq
  simp only [response]
  rw [e, (acceleratedWightman_periodic ha.ne').sub_eq, he, exp_add, ← ofReal_exp, mul_assoc]

/-! #### The double pole

`sinh w = w φ(w)` with `φ = dslope sinh 0`. -/

private theorem sinh_eq_mul_dslope (w : ℂ) : sinh w = w * dslope sinh 0 w := by
  have h := sub_smul_dslope sinh 0 w
  rw [sub_zero, sinh_zero, sub_zero, smul_eq_mul] at h
  exact h.symm

private theorem dslope_sinh_zero : dslope sinh 0 0 = 1 := by
  rw [dslope_same, Complex.deriv_sinh, cosh_zero]

private theorem differentiable_dslope_sinh : Differentiable ℂ (dslope sinh 0) := fun _ =>
  ((differentiableOn_dslope (s := univ) univ_mem).2
    differentiable_sinh.differentiableOn).differentiableAt univ_mem

private theorem dslope_sinh_ne_zero {w : ℂ} (him : |w.im| < π) : dslope sinh 0 w ≠ 0 := by
  intro h
  have hs : sinh w = 0 := by rw [sinh_eq_mul_dslope, h, mul_zero]
  have hw : w = 0 := by
    by_cases hi : w.im = 0
    · have h3 := norm_sinh_sq w
      rw [hs, norm_zero, hi, Real.sin_zero] at h3
      have : Real.sinh w.re ^ 2 = 0 := by linear_combination -h3
      exact Complex.ext (Real.sinh_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)) hi
    · exact absurd hs (sinh_ne_zero_of_im hi him)
  rw [hw, dslope_sinh_zero] at h
  exact one_ne_zero h

/-- `φ'(0) = 0`, because `φ` is even. -/
private theorem hasDerivAt_dslope_sinh_zero : HasDerivAt (dslope sinh 0) 0 0 := by
  have heven : ∀ w : ℂ, dslope sinh 0 (-w) = dslope sinh 0 w := fun w => by
    rcases eq_or_ne w 0 with rfl | hw
    · rw [neg_zero]
    refine mul_left_cancel₀ (neg_ne_zero.2 hw) ?_
    rw [← sinh_eq_mul_dslope, sinh_neg, sinh_eq_mul_dslope w, neg_mul]
  have h1 := (differentiable_dslope_sinh 0).hasDerivAt
  have h2 : HasDerivAt (fun w => dslope sinh 0 (-w)) (deriv (dslope sinh 0) 0 * -1) 0 :=
    HasDerivAt.comp (h₂ := dslope sinh 0) (0 : ℂ) (by rwa [neg_zero]) (hasDerivAt_neg 0)
  rw [funext heven] at h2
  have h3 := h1.unique h2
  exact h1.congr_deriv (by linear_combination h3 / 2)

/-- The Taylor expansion to second order, with the remainder written with `dslope`. -/
private theorem eq_taylor_dslope (G : ℂ → ℂ) (z : ℂ) :
    G z = G 0 + deriv G 0 * z + z ^ 2 * dslope (dslope G 0) 0 z := by
  have h1 := sub_smul_dslope G 0 z
  have h2 := sub_smul_dslope (dslope G 0) 0 z
  rw [sub_zero, smul_eq_mul] at h1
  rw [sub_zero, smul_eq_mul, dslope_same] at h2
  linear_combination -h1 - z * h2

/-- The pole at `0`: the integrals below and above it differ by `-ω/2π`. -/
private theorem lineIntegral_sub_lineIntegral (ha : 0 < a) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < π / a) :
    lineIntegral a ω (-δ) - lineIntegral a ω δ = -(ω / (2 * π)) := by
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have haδ : a * δ < π := by
    rw [lt_div_iff₀ ha] at hδ'
    linarith
  -- the strip `|Im z| < 2π/a`
  set S : Set ℂ := {z | |z.im| < 2 * π / a} with hS
  have hSo : IsOpen S := isOpen_lt (continuous_abs.comp continuous_im) continuous_const
  have hS0 : S ∈ 𝓝 (0 : ℂ) := hSo.mem_nhds (by
    change |(0 : ℂ).im| < 2 * π / a
    rw [zero_im, abs_zero]
    positivity)
  set φ : ℂ → ℂ := dslope sinh 0 with hφ
  have hφne : ∀ z ∈ S, φ (a * z / 2) ≠ 0 := fun z hz => by
    refine dslope_sinh_ne_zero ?_
    rw [im_half, abs_div, abs_mul, abs_of_pos ha, abs_two]
    have hz' : |z.im| < 2 * π / a := hz
    rw [lt_div_iff₀ ha] at hz'
    linarith
  -- the regular factor `G` and its second order remainder `K`
  set G : ℂ → ℂ := fun z => exp (-(I * ω * z)) / φ (a * z / 2) ^ 2 with hG
  have hGd : DifferentiableOn ℂ G S := fun z hz => by
    refine DifferentiableAt.differentiableWithinAt ?_
    exact (by fun_prop : DifferentiableAt ℂ (fun z => exp (-(I * ω * z))) z).div
      (((differentiable_dslope_sinh _).comp z (by fun_prop)).pow 2) (pow_ne_zero 2 (hφne z hz))
  have hG0 : G 0 = 1 := by simp [hG, hφ]
  have hG' : deriv G 0 = -(I * ω) := by
    have h1 : HasDerivAt (fun z : ℂ => exp (-(I * ω * z))) (-(I * ω)) 0 := by
      refine (((hasDerivAt_id (0 : ℂ)).const_mul (I * ω)).neg).cexp.congr_deriv ?_
      simp
    have h2 : HasDerivAt (fun z : ℂ => φ (a * z / 2)) 0 0 := by
      have h := HasDerivAt.comp (h₂ := φ) (h := fun z : ℂ => a * z / 2) (0 : ℂ)
        (by simpa using hasDerivAt_dslope_sinh_zero)
        (((hasDerivAt_id (0 : ℂ)).const_mul (a : ℂ)).div_const 2)
      rw [zero_mul] at h
      exact h
    have h3 := h1.div (h2.pow 2) (by simp [hφ])
    refine (h3.congr_deriv ?_).deriv
    simp [hφ]
  set K : ℂ → ℂ := dslope (dslope G 0) 0 with hK
  have hKd : DifferentiableOn ℂ K S :=
    (differentiableOn_dslope hS0).2 ((differentiableOn_dslope hS0).2 hGd)
  have hexp : ∀ z : ℂ, G z = 1 - I * ω * z + z ^ 2 * K z := fun z => by
    rw [eq_taylor_dslope G z, hG0, hG', hK]
    ring
  -- the principal part
  set c : ℂ := -(1 / (4 * π ^ 2)) with hc
  have hsplit : ∀ z : ℂ, z ≠ 0 → response a ω z
      = c * (z ^ 2)⁻¹ + -c * (I * ω) * z⁻¹ + c * K z := fun z hz => by
    have h1 : response a ω z = c * (z ^ 2)⁻¹ * G z := by
      rw [response, acceleratedWightman, sinh_eq_mul_dslope, ← hφ, hG, hc]
      field_simp
      ring
    rw [h1, hexp]
    field_simp
    ring
  have hsin : ∀ y : ℝ, |y| = δ → Real.sin (a * y / 2) ≠ 0 := fun y hy h => by
    have h1 : |a * y / 2| < π := by
      rw [abs_div, abs_mul, abs_of_pos ha, abs_two, hy]
      linarith [Real.pi_pos]
    rw [Real.sin_eq_zero_iff_of_lt_of_lt (abs_lt.1 h1).1 (abs_lt.1 h1).2, div_eq_zero_iff,
      mul_eq_zero] at h
    rcases h with (h | h) | h
    · exact ha.ne' h
    · rw [h, abs_zero] at hy
      exact hδ.ne hy
    · exact two_ne_zero h
  have hmain := integral_horizontal_sub_eq_of_pole (f := response a ω) (H := fun z => c * K z)
    (c₂ := c) (c₁ := -c * (I * ω)) hδ ?_ (fun z _ hz => hsplit z hz)
    (integrable_response ha (hsin _ (by rw [abs_neg, abs_of_pos hδ])))
    (integrable_response ha (hsin _ (abs_of_pos hδ)))
    (tendsto_vertical ha (-δ) δ (s := fun R => R) fun _ => rfl)
    (tendsto_vertical ha (-δ) δ (s := fun R => -R) abs_neg)
  · rw [lineIntegral, lineIntegral, hmain, hc]
    field_simp
    linear_combination (4 : ℂ) * ω * I_sq
  · refine (hKd.const_mul c).mono fun z hz => ?_
    have h1 : |z.im| ≤ δ := abs_le.2 hz
    have h2 : π / a < 2 * π / a := by
      gcongr
      linarith [Real.pi_pos]
    exact (h1.trans_lt hδ').trans h2

/-- **The thermal spectrum of the accelerated observer** (Unruh): for `0 < ε < 2π/a` and `ω ≠ 0`,
`∫ e^{-iω(τ - iε)} W(τ - iε) dτ = (ω/2π)/(e^{2πω/a} - 1)`, Planck's law with the temperature
`a/(2π)`. -/
theorem integral_acceleratedWightman (ha : 0 < a) (hω : ω ≠ 0) (hε : 0 < ε) (hε' : ε < 2 * π / a) :
    Integrable (fun τ : ℝ => exp (-(I * ω * (τ - ε * I))) * acceleratedWightman a (τ - ε * I))
      ∧ ∫ τ : ℝ, exp (-(I * ω * (τ - ε * I))) * acceleratedWightman a (τ - ε * I)
        = ((ω / (2 * π)) / (Real.exp (2 * π * ω / a) - 1) : ℝ) := by
  have e : (fun τ : ℝ => exp (-(I * ω * (τ - ε * I))) * acceleratedWightman a (τ - ε * I))
      = fun τ : ℝ => response a ω (τ + (-ε : ℝ) * I) := by
    funext τ
    have h : (τ : ℂ) + (-ε : ℝ) * I = τ - ε * I := by
      push_cast
      ring
    rw [h, response]
  have h1 : -(2 * π / a) < -ε := neg_lt_neg hε'
  have h2 : -ε < 0 := neg_neg_of_pos hε
  rw [e]
  refine ⟨integrable_response ha (sin_ne_zero_of_strip ha h1 h2), ?_⟩
  change lineIntegral a ω (-ε) = _
  have hπa : 0 < π / a := div_pos Real.pi_pos ha
  set δ := π / a / 2 with hδ
  have hδ0 : 0 < δ := half_pos hπa
  have hδ1 : δ < π / a := half_lt_self hπa
  have h2πa : 2 * π / a = 2 * (π / a) := by ring
  have hA : lineIntegral a ω (-δ) = lineIntegral a ω (-ε) :=
    lineIntegral_eq ha (by linarith) (by linarith) h1 h2
  have hB : lineIntegral a ω (δ - 2 * π / a) = lineIntegral a ω (-ε) :=
    lineIntegral_eq ha (by linarith) (by linarith) h1 h2
  have hC := lineIntegral_sub_lineIntegral (ω := ω) ha hδ0 hδ1
  have hD := lineIntegral_sub_period (ω := ω) ha δ
  rw [hB] at hD
  have hx : 2 * π * ω / a ≠ 0 := div_ne_zero (mul_ne_zero Real.two_pi_pos.ne' hω) ha.ne'
  have hne : Real.exp (2 * π * ω / a) - 1 ≠ 0 := by
    rw [sub_ne_zero, Ne, Real.exp_eq_one_iff]
    exact hx
  have hne' : (Real.exp (2 * π * ω / a) : ℂ) - 1 ≠ 0 := by exact_mod_cast hne
  have hE : lineIntegral a ω δ = Real.exp (2 * π * ω / a) * lineIntegral a ω (-ε) := by
    rw [hD, ← mul_assoc, ← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      ofReal_one, one_mul]
  rw [hA, hE] at hC
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [ofReal_div, ofReal_sub, ofReal_one, eq_div_iff hne']
  push_cast at hC ⊢
  linear_combination -hC

end PhysicsMath.Relativity.BlackHoles
