module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.Trigonometric
public import PhysicsMath.Mathematics.ScalarLinearODE

/-!
# Strong coupling: light and mirror exchange quanta

For red detuning at the frequency of the mirror, `Δ = -Ω`, the coupling that matters is
`ħ g (a†b + a b†)` between the light `a` and the mirror `b`. In the frame rotating with `Ω`,

`a' = -(κ/2) a - i g b`, `b' = -(Γ/2) b - i g a`.

The two eigenfrequencies are `-i (κ+Γ)/4 ± √(g² - (κ-Γ)²/16)`: **they split exactly if
`g > |κ - Γ|/4`**. At `g = |κ - Γ|/4 ≠ 0` there is only one mode and a motion grows like `t` times
it (an exceptional point). Without losses one quantum goes over to the mirror with the
probability `sin² gt`. For blue detuning, `Δ = +Ω`, the coupling is `ħ g (a†b† + a b)`: from the
vacuum it creates pairs, `⟨n_a⟩ = ⟨n_b⟩ = sinh² gt`, and the difference of the two numbers is
conserved.

## Physical assumptions
Inputs: the two coupling Hamiltonians above (the linearized coupling in the rotating wave
approximation, `g, κ, Γ ≪ Ω`), with losses that damp the amplitudes; the equations of the means
`a, b` (for one quantum they are also those of the two amplitudes of the state), and for the pairs
the equations of Heisenberg for the moments `⟨a†a⟩`, `⟨b†b⟩`, `⟨a b⟩` without losses.

## Main definitions
- `IsExchangeMotion`, `modePolynomial`, `IsPairMotion`

## Main results
- `exists_mode_iff`, `modePolynomial_eq_zero_iff`, `exists_split_iff`
- `exceptionalPoint_motion`, `mode_at_exceptionalPoint`
- `exchange_solution`, `exchange_probability`
- `IsPairMotion.number_difference`, `IsPairMotion.number_eq_sinh_sq`

## Not covered
The quantum noise of the losses, and the corrections to the rotating wave approximation.

## References
- J. M. Dobrindt, I. Wilson-Rae, T. J. Kippenberg, *Parametric normal-mode splitting in cavity
  optomechanics*, Phys. Rev. Lett. 101, 263602 (2008)
- M. Aspelmeyer, T. J. Kippenberg, F. Marquardt, *Cavity optomechanics*, Rev. Mod. Phys. 86, 1391
  (2014)
-/

@[expose] public section

open Complex PhysicsMath.Mathematics
open scoped ComplexConjugate

namespace PhysicsMath.Optics.Optomechanics

/-- The equations of the amplitudes `a` of the light and `b` of the mirror with the coupling
`ħ g (a†b + a b†)` and the energy loss rates `κ`, `Γ`. -/
structure IsExchangeMotion (κ Γ g : ℝ) (a b : ℝ → ℂ) : Prop where
  /-- The equation of the light. -/
  light : ∀ t, HasDerivAt a (-(κ / 2) * a t - I * g * b t) t
  /-- The equation of the mirror. -/
  mirror : ∀ t, HasDerivAt b (-(Γ / 2) * b t - I * g * a t) t

/-- The determinant `(κ/2 - iω)(Γ/2 - iω) + g²` whose zeros are the eigenfrequencies. -/
noncomputable def modePolynomial (κ Γ g : ℝ) (ω : ℂ) : ℂ :=
  (κ / 2 - I * ω) * (Γ / 2 - I * ω) + g ^ 2

variable {κ Γ g : ℝ}

private theorem hasDerivAt_mode (A z : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => A * exp (z * s)) (z * (A * exp (z * t))) t := by
  have h := (((hasDerivAt_id (t : ℂ)).const_mul z).cexp.comp_ofReal).const_mul A
  refine h.congr_deriv ?_
  simp only [id]
  ring

/-- A motion `(A, B) e^{-iωt}` solves the equations exactly if `(A, B)` is a null vector. -/
private theorem isMode_iff (ω A B : ℂ) :
    IsExchangeMotion κ Γ g (fun t => A * exp (-I * ω * t)) (fun t => B * exp (-I * ω * t))
      ↔ (κ / 2 - I * ω) * A + I * g * B = 0 ∧ (Γ / 2 - I * ω) * B + I * g * A = 0 := by
  constructor
  · intro h
    have h1 := (h.light 0).unique (hasDerivAt_mode A (-I * ω) 0)
    have h2 := (h.mirror 0).unique (hasDerivAt_mode B (-I * ω) 0)
    simp only [ofReal_zero, mul_zero, exp_zero, mul_one] at h1 h2
    exact ⟨by linear_combination -h1, by linear_combination -h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun t => (hasDerivAt_mode A (-I * ω) t).congr_deriv ?_,
      fun t => (hasDerivAt_mode B (-I * ω) t).congr_deriv ?_⟩
    · linear_combination (exp (-I * ω * t)) * h1
    · linear_combination (exp (-I * ω * t)) * h2

/-- **The eigenfrequencies** are the zeros of the determinant. -/
theorem exists_mode_iff (κ Γ g : ℝ) (ω : ℂ) :
    (∃ A B : ℂ, (A ≠ 0 ∨ B ≠ 0) ∧ IsExchangeMotion κ Γ g (fun t => A * exp (-I * ω * t))
      (fun t => B * exp (-I * ω * t))) ↔ modePolynomial κ Γ g ω = 0 := by
  simp only [isMode_iff, modePolynomial]
  set p : ℂ := κ / 2 - I * ω with hp
  set q : ℂ := Γ / 2 - I * ω with hq
  have hI : (I * g) * (I * g) = -(g : ℂ) ^ 2 := by linear_combination (g : ℂ) ^ 2 * I_sq
  constructor
  · rintro ⟨A, B, hne, h1, h2⟩
    have hA : (p * q + g ^ 2) * A = 0 := by
      linear_combination q * h1 - (I * g) * h2 + A * hI
    have hB : (p * q + g ^ 2) * B = 0 := by
      linear_combination p * h2 - (I * g) * h1 + B * hI
    rcases hne with h | h
    · exact (mul_eq_zero.1 hA).resolve_right h
    · exact (mul_eq_zero.1 hB).resolve_right h
  · intro h
    by_cases hg : g = 0
    · rw [hg, ofReal_zero, zero_pow two_ne_zero, add_zero, mul_eq_zero] at h
      rcases h with h | h
      · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h], by simp [hg]⟩
      · exact ⟨0, 1, Or.inr one_ne_zero, by simp [hg], by simp [h]⟩
    · refine ⟨-(I * g), p, Or.inl (neg_ne_zero.2 (mul_ne_zero I_ne_zero (ofReal_ne_zero.2 hg))),
        by ring, by linear_combination h - hI⟩

/-- The eigenfrequencies are `-i (κ+Γ)/4 ± r` with `r² = g² - (κ-Γ)²/16`. -/
theorem modePolynomial_eq_zero_iff {r : ℂ} (hr : r ^ 2 = g ^ 2 - (κ - Γ) ^ 2 / 16) (ω : ℂ) :
    modePolynomial κ Γ g ω = 0
      ↔ ω = -I * ((κ + Γ) / 4) + r ∨ ω = -I * ((κ + Γ) / 4) - r := by
  have e : modePolynomial κ Γ g ω
      = -((ω - (-I * ((κ + Γ) / 4) + r)) * (ω - (-I * ((κ + Γ) / 4) - r))) := by
    unfold modePolynomial
    linear_combination (ω ^ 2 + ((κ : ℂ) + Γ) ^ 2 / 16) * I_sq - hr
  rw [e, neg_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- **The two frequencies split exactly if `g > |κ - Γ|/4`.** -/
theorem exists_split_iff (hg : 0 ≤ g) :
    (∃ ω₁ ω₂ : ℂ, modePolynomial κ Γ g ω₁ = 0 ∧ modePolynomial κ Γ g ω₂ = 0 ∧ ω₁.re ≠ ω₂.re)
      ↔ |κ - Γ| / 4 < g := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((g : ℂ) ^ 2 - (κ - Γ) ^ 2 / 16) two_pos
  have hr' : r ^ 2 = ((g ^ 2 - (κ - Γ) ^ 2 / 16 : ℝ) : ℂ) := by
    rw [hr]
    push_cast
    ring
  have e : (-I * (((κ : ℂ) + Γ) / 4)).re = 0 := by simp
  have hre : r.re ≠ 0 ↔ |κ - Γ| / 4 < g := by
    have h1 := congrArg re hr'
    have h2 := congrArg im hr'
    rw [ofReal_re, sq, mul_re] at h1
    rw [ofReal_im, sq, mul_im] at h2
    have h3 : |κ - Γ| / 4 < g ↔ 0 < g ^ 2 - (κ - Γ) ^ 2 / 16 := by
      have h4 : (|κ - Γ| / 4) ^ 2 = (κ - Γ) ^ 2 / 16 := by
        rw [div_pow, sq_abs]
        ring
      rw [sub_pos, ← h4, pow_lt_pow_iff_left₀ (by positivity) hg two_ne_zero]
    have h5 : r.re * r.im = 0 := by linear_combination h2 / 2
    rw [h3]
    constructor
    · intro h
      rw [(mul_eq_zero.1 h5).resolve_left h, mul_zero, sub_zero] at h1
      rw [← h1]
      exact mul_self_pos.2 h
    · intro h h0
      rw [h0, mul_zero, zero_sub] at h1
      linarith [mul_self_nonneg r.im]
  rw [← hre]
  constructor
  · rintro ⟨ω₁, ω₂, h1, h2, hne⟩ h0
    have key : ∀ ω, modePolynomial κ Γ g ω = 0 → ω.re = 0 := fun ω h => by
      rcases (modePolynomial_eq_zero_iff hr ω).1 h with h | h <;>
        simp only [h, add_re, sub_re, e, h0, add_zero, sub_zero]
    exact hne ((key _ h1).trans (key _ h2).symm)
  · intro h
    refine ⟨_, _, (modePolynomial_eq_zero_iff hr _).2 (Or.inl rfl),
      (modePolynomial_eq_zero_iff hr _).2 (Or.inr rfl), fun hc => h ?_⟩
    rw [add_re, sub_re, e, zero_add, zero_sub] at hc
    linarith

/-- **The exceptional point**: for `g² = (κ - Γ)²/16` a motion grows like `t` times the decaying
exponential. -/
theorem exceptionalPoint_motion (h : g ^ 2 = (κ - Γ) ^ 2 / 16) :
    IsExchangeMotion κ Γ g
      (fun t => (1 - (κ - Γ) / 4 * t) * exp (-((κ + Γ) / 4) * t))
      (fun t => -(I * g * t) * exp (-((κ + Γ) / 4) * t)) := by
  have hg : (g : ℂ) ^ 2 = (κ - Γ) ^ 2 / 16 := by exact_mod_cast h
  have ht : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := fun t =>
    (hasDerivAt_id t).ofReal_comp
  have he : ∀ t : ℝ, HasDerivAt (fun s : ℝ => exp (-((κ + Γ) / 4) * s))
      (-((κ + Γ) / 4) * exp (-((κ + Γ) / 4) * t)) t := fun t => by
    have := hasDerivAt_mode 1 (-(((κ : ℂ) + Γ) / 4)) t
    simpa only [one_mul] using this
  refine ⟨fun t => ((((ht t).const_mul (((κ : ℂ) - Γ) / 4)).const_sub 1).mul
    (he t)).congr_deriv ?_, fun t => ((((ht t).const_mul (I * g)).neg).mul (he t)).congr_deriv ?_⟩
  · linear_combination ((t : ℂ) * exp (-((κ + Γ) / 4) * t)) * hg
      - ((t : ℂ) * (g : ℂ) ^ 2 * exp (-((κ + Γ) / 4) * t)) * I_sq
  · simp only [Pi.neg_apply]
    ring

/-- At the exceptional point there is only one mode: every `(A, B) e^{-iωt}` has
`-iω = -(κ+Γ)/4` and `g B = i (κ - Γ)/4 A`. -/
theorem mode_at_exceptionalPoint (h : g ^ 2 = (κ - Γ) ^ 2 / 16) {ω A B : ℂ}
    (hne : A ≠ 0 ∨ B ≠ 0)
    (hm : IsExchangeMotion κ Γ g (fun t => A * exp (-I * ω * t)) (fun t => B * exp (-I * ω * t))) :
    -I * ω = -((κ + Γ) / 4) ∧ g * B = I * ((κ - Γ) / 4) * A := by
  have hp := (exists_mode_iff κ Γ g ω).1 ⟨A, B, hne, hm⟩
  have hr : (0 : ℂ) ^ 2 = g ^ 2 - (κ - Γ) ^ 2 / 16 := by
    have : (g : ℂ) ^ 2 = (κ - Γ) ^ 2 / 16 := by exact_mod_cast h
    rw [this, sub_self, zero_pow two_ne_zero]
  have hω : ω = -I * ((κ + Γ) / 4) := by
    simpa only [add_zero, sub_zero, or_self] using (modePolynomial_eq_zero_iff hr ω).1 hp
  have hs : -I * ω = -((κ + Γ) / 4) := by
    rw [hω]
    linear_combination (((κ : ℂ) + Γ) / 4) * I_sq
  refine ⟨hs, ?_⟩
  have h1 := ((isMode_iff ω A B).1 hm).1
  linear_combination (-I) * h1 + I * A * hs + (g * B : ℂ) * I_sq

/-! ### Without losses -/

/-- Without losses the motion is a rotation between light and mirror. -/
theorem exchange_solution {a b : ℝ → ℂ} (h : IsExchangeMotion 0 0 g a b) (t : ℝ) :
    a t = a 0 * Real.cos (g * t) - I * b 0 * Real.sin (g * t)
      ∧ b t = b 0 * Real.cos (g * t) - I * a 0 * Real.sin (g * t) := by
  have hp : ∀ s, HasDerivAt (fun s => a s + b s) (-(I * g) * (a s + b s)) s := fun s => by
    refine ((h.light s).add (h.mirror s)).congr_deriv ?_
    rw [ofReal_zero]
    ring
  have hm : ∀ s, HasDerivAt (fun s => a s - b s) ((I * g) * (a s - b s)) s := fun s => by
    refine ((h.light s).sub (h.mirror s)).congr_deriv ?_
    rw [ofReal_zero]
    ring
  have h1 := eq_cexp_mul_of_hasDerivAt hp t
  have h2 := eq_cexp_mul_of_hasDerivAt hm t
  have e1 : exp (t * -(I * g)) = Real.cos (g * t) - I * Real.sin (g * t) := by
    rw [show (t : ℂ) * -(I * g) = (-(g * t : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
      cos_neg, sin_neg, ofReal_cos, ofReal_sin]
    ring
  have e2 : exp (t * (I * g)) = Real.cos (g * t) + I * Real.sin (g * t) := by
    rw [show (t : ℂ) * (I * g) = ((g * t : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
      ofReal_cos, ofReal_sin]
    ring
  rw [e1] at h1
  rw [e2] at h2
  exact ⟨by linear_combination (h1 + h2) / 2, by linear_combination (h1 - h2) / 2⟩

/-- **One quantum of light is in the mirror with the probability `sin² gt`.** -/
theorem exchange_probability {a b : ℝ → ℂ} (h : IsExchangeMotion 0 0 g a b) (ha : a 0 = 1)
    (hb : b 0 = 0) (t : ℝ) :
    ‖b t‖ ^ 2 = Real.sin (g * t) ^ 2 ∧ ‖a t‖ ^ 2 = Real.cos (g * t) ^ 2 := by
  obtain ⟨h1, h2⟩ := exchange_solution h t
  rw [h1, h2, ha, hb]
  simp only [one_mul, mul_zero, zero_mul, sub_zero, zero_sub, mul_one, norm_neg, norm_mul,
    norm_I, Complex.norm_real, Real.norm_eq_abs, sq_abs, and_self]

/-! ### Blue detuning: pairs -/

/-- The equations of the moments `n_a = ⟨a†a⟩`, `n_b = ⟨b†b⟩`, `c = ⟨ab⟩` for the coupling
`ħ g (a†b† + a b)` without losses. -/
structure IsPairMotion (g : ℝ) (na nb : ℝ → ℝ) (c : ℝ → ℂ) : Prop where
  /-- The number of photons. -/
  light : ∀ t, HasDerivAt na (-(2 * g * (c t).im)) t
  /-- The number of quanta of the mirror. -/
  mirror : ∀ t, HasDerivAt nb (-(2 * g * (c t).im)) t
  /-- The correlation of the pairs. -/
  pair : ∀ t, HasDerivAt c (-(I * g) * (na t + nb t + 1)) t

/-- The moments that start from the vacuum. -/
theorem isPairMotion_vacuum (g : ℝ) :
    IsPairMotion g (fun t => Real.sinh (g * t) ^ 2) (fun t => Real.sinh (g * t) ^ 2)
      (fun t => -I * (Real.sinh (g * t) * Real.cosh (g * t) : ℝ)) := by
  have hg : ∀ t : ℝ, HasDerivAt (fun s => g * s) g t := fun t => by
    simpa using (hasDerivAt_id t).const_mul g
  have hn : ∀ t : ℝ, HasDerivAt (fun s => Real.sinh (g * s) ^ 2)
      (-(2 * g * (-I * (Real.sinh (g * t) * Real.cosh (g * t) : ℝ)).im)) t := fun t => by
    refine ((hg t).sinh.pow 2).congr_deriv ?_
    rw [neg_mul, neg_im, I_mul_im, ofReal_re]
    push_cast
    ring
  refine ⟨hn, hn, fun t => ?_⟩
  refine (((hg t).sinh.mul (hg t).cosh).ofReal_comp.const_mul (-I)).congr_deriv ?_
  have h : (Real.cosh (g * t) : ℂ) ^ 2 = (Real.sinh (g * t) : ℂ) ^ 2 + 1 := by
    exact_mod_cast Real.cosh_sq (g * t)
  push_cast at h ⊢
  linear_combination (-(I * g)) * h

/-- **Quanta are created in pairs**: the difference of the numbers is conserved. -/
theorem IsPairMotion.number_difference {na nb : ℝ → ℝ} {c : ℝ → ℂ} (h : IsPairMotion g na nb c)
    (t : ℝ) : na t - nb t = na 0 - nb 0 := by
  have hd : ∀ s, HasDerivAt (fun s => na s - nb s) 0 s := fun s =>
    ((h.light s).sub (h.mirror s)).congr_deriv (sub_self _)
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

private theorem eq_exp_mul {y : ℝ → ℝ} {k : ℝ} (h : ∀ s, HasDerivAt y (k * y s) s) (t : ℝ) :
    y t = Real.exp (k * t) * y 0 := by
  have := eq_cexp_mul_of_hasDerivAt (u := fun s => (y s : ℂ)) (z := k)
    (fun s => (h s).ofReal_comp.congr_deriv (by push_cast; rfl)) t
  rw [mul_comm k]
  exact_mod_cast this

/-- **From the vacuum each side gets `sinh² gt` quanta.** -/
theorem IsPairMotion.number_eq_sinh_sq {na nb : ℝ → ℝ} {c : ℝ → ℂ} (h : IsPairMotion g na nb c)
    (ha : na 0 = 0) (hb : nb 0 = 0) (hc : c 0 = 0) (t : ℝ) :
    na t = Real.sinh (g * t) ^ 2 ∧ nb t = Real.sinh (g * t) ^ 2 := by
  have him : ∀ s, HasDerivAt (fun s => (c s).im) (-(g * (na s + nb s + 1))) s := fun s => by
    refine (imCLM.hasFDerivAt.comp_hasDerivAt s (h.pair s)).congr_deriv ?_
    simp
  have hp : ∀ k : ℝ, k ^ 2 = 4 * g ^ 2 → ∀ s,
      HasDerivAt (fun s => na s + nb s + 1 - k / g * (c s).im)
        (k * (na s + nb s + 1 - k / g * (c s).im)) s := fun k hk s => by
    refine ((((h.light s).add (h.mirror s)).add_const 1).sub
      ((him s).const_mul (k / g))).congr_deriv ?_
    rcases eq_or_ne g 0 with hg | hg
    · have : k = 0 := by
        rw [hg, zero_pow two_ne_zero, mul_zero, sq_eq_zero_iff] at hk
        exact hk
      simp [hg, this]
    · field_simp
      linear_combination (c s).im * hk
  have h1 := eq_exp_mul (hp (2 * g) (by ring)) t
  have h2 := eq_exp_mul (hp (-(2 * g)) (by ring)) t
  simp only [ha, hb, hc, zero_im, mul_zero, add_zero, sub_zero, zero_add, mul_one] at h1 h2
  have hd := h.number_difference t
  rw [ha, hb, sub_zero] at hd
  have hsum : na t + nb t = 2 * Real.sinh (g * t) ^ 2 := by
    have e1 : Real.exp (2 * g * t) = Real.exp (g * t) ^ 2 := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    have e2 : Real.exp (-(2 * g) * t) = (Real.exp (g * t))⁻¹ ^ 2 := by
      rw [← Real.exp_neg, sq, ← Real.exp_add]
      congr 1
      ring
    have hne := (Real.exp_pos (g * t)).ne'
    have hk : -(2 * g) / g * (c t).im = -(2 * g / g * (c t).im) := by ring
    rw [e1] at h1
    rw [e2, hk] at h2
    have e3 : Real.sinh (g * t) = (Real.exp (g * t) - (Real.exp (g * t))⁻¹) / 2 := by
      rw [Real.sinh_eq, Real.exp_neg]
    have e4 : Real.exp (g * t) * (Real.exp (g * t))⁻¹ = 1 := mul_inv_cancel₀ hne
    rw [e3]
    linear_combination (h1 + h2) / 2 + e4
  exact ⟨by linarith, by linarith⟩

end PhysicsMath.Optics.Optomechanics
