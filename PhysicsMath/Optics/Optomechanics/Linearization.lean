module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.Trigonometric
public import PhysicsMath.Mathematics.ForcedLinearDecay
public import PhysicsMath.Mathematics.QuarticRouthHurwitz
public import PhysicsMath.Optics.Optomechanics.RadiationPressure

/-!
# Small motions about a stationary state

About a stationary state with the amplitude `α₀` and the effective detuning `δ = Δ + G x₀` the
deviations `c` of the light and `x` of the mirror obey

`c' = (i δ - κ/2) c + i G α₀ x`, `m x'' = -m Ω² x - m Γ x' + ħ G · 2 Re (ᾱ₀ c)`.

Their exponential solutions `e^{λt}` belong to the roots of the quartic
`(λ² + Γ λ + Ω²)((λ + κ/2)² + δ²) + w`, `w = 2 ħ G² |α₀|² δ / m`, and **all solutions tend to zero
exactly if all roots have negative real parts**. `Stability.lean` decides when that is so.

## Physical assumptions
Those of `RadiationPressure.lean`, linearized about a stationary state.

## Main definitions
- `Setup.IsLinearMotion`, `Setup.IsLinearlyStable`, `Setup.stiffness`, `Setup.charPoly`
- `Setup.drivenField`: the light that follows an exponential motion of the mirror

## Main results
- `Setup.hasDerivAt_fieldRate_line`, `Setup.hasDerivAt_mirrorAccel_line`: the linearization
- `Setup.force_drivenField`, `Setup.exists_motion_of_root`
- `Setup.isLinearlyStable_iff_roots`

## References
- M. Aspelmeyer, T. J. Kippenberg, F. Marquardt, *Cavity optomechanics*, Rev. Mod. Phys. 86, 1391
  (2014)
-/

@[expose] public section

open Complex Set Filter PhysicsMath.Mathematics
open scoped Topology ComplexConjugate

namespace PhysicsMath.Optics.Optomechanics.Setup

variable (S : Setup) (α₀ : ℂ) (δ E : ℝ)

/-! ### The linearized equations -/

/-- The equations of small deviations `c`, `x` from a stationary state with the amplitude `α₀`
and the effective detuning `δ`, for times `t ≥ 0`. -/
structure IsLinearMotion (c : ℝ → ℂ) (x v : ℝ → ℝ) : Prop where
  /-- The equation of the light. -/
  field : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt c
    ((I * δ - S.loss / 2) * c t + I * S.pull * α₀ * x t) (Ici 0) t
  /-- The velocity of the mirror. -/
  position : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (v t) (Ici 0) t
  /-- Newton's equation with the change of the force of the light. -/
  newton : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt v
    (-(S.freq ^ 2 * x t) - S.damping * v t
      + S.hbar * S.pull * (2 * (conj α₀ * c t).re) / S.mass) (Ici 0) t

/-- The equation of the light is the linearization of the full one. -/
theorem hasDerivAt_fieldRate_line (x₀ x : ℝ) (c : ℂ) :
    HasDerivAt (fun ε : ℝ => S.fieldRate E (α₀ + ε * c) (x₀ + ε * x))
      ((I * (S.detuning + S.pull * x₀ : ℝ) - S.loss / 2) * c + I * S.pull * α₀ * x) 0 := by
  have hε : HasDerivAt (fun ε : ℝ => (ε : ℂ)) 1 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have h1 := ((((((hε.mul_const (x : ℂ)).const_add (x₀ : ℂ)).const_mul (S.pull : ℂ)).const_add
    (S.detuning : ℂ)).const_mul I).sub_const (S.loss / 2 : ℂ))
  have h2 := (h1.mul ((hε.mul_const c).const_add α₀)).add_const (E : ℂ)
  have e : (fun ε : ℝ => S.fieldRate E (α₀ + ε * c) (x₀ + ε * x))
      = fun ε : ℝ => (I * (S.detuning + S.pull * (x₀ + ε * x)) - S.loss / 2) * (α₀ + ε * c)
        + E := by
    funext ε
    simp only [fieldRate, ofReal_add, ofReal_mul]
  rw [e]
  refine h2.congr_deriv ?_
  push_cast
  ring

/-- The equation of the mirror is the linearization of the full one. -/
theorem hasDerivAt_mirrorAccel_line (x₀ x v : ℝ) (c : ℂ) :
    HasDerivAt (fun ε : ℝ => S.mirrorAccel (α₀ + ε * c) (x₀ + ε * x) (ε * v))
      (-(S.freq ^ 2 * x) - S.damping * v
        + S.hbar * S.pull * (2 * (conj α₀ * c).re) / S.mass) 0 := by
  have hε : HasDerivAt (fun ε : ℝ => ε) 1 0 := hasDerivAt_id (0 : ℝ)
  have hn : HasDerivAt (fun ε : ℝ => ‖α₀ + ε * c‖ ^ 2) (2 * (conj α₀ * c).re) 0 := by
    have e : (fun ε : ℝ => ‖α₀ + ε * c‖ ^ 2)
        = fun ε : ℝ => normSq α₀ + ε ^ 2 * normSq c + 2 * (ε * (conj α₀ * c).re) := by
      funext ε
      rw [← normSq_eq_norm_sq, normSq_add, normSq_mul, normSq_ofReal, ← sq]
      have : (α₀ * conj ((ε : ℂ) * c)).re = ε * (conj α₀ * c).re := by
        simp only [map_mul, conj_ofReal, mul_re, mul_im, ofReal_re, ofReal_im, conj_re, conj_im]
        ring
      rw [this]
    rw [e]
    refine ((((hε.pow 2).mul_const (normSq c)).const_add (normSq α₀)).add
      ((hε.mul_const (conj α₀ * c).re).const_mul 2)).congr_deriv ?_
    ring
  have h := (((((hε.mul_const x).const_add x₀).const_mul (S.freq ^ 2)).neg).sub
    ((hε.mul_const v).const_mul S.damping)).add
    ((hn.const_mul (S.hbar * S.pull)).div_const S.mass)
  refine h.congr_deriv ?_
  ring

/-! ### Exponential motions -/

/-- The coefficient `w = 2 ħ G² |α₀|² δ / m` of the light in the characteristic polynomial. -/
noncomputable def stiffness : ℝ := 2 * S.hbar * S.pull ^ 2 * ‖α₀‖ ^ 2 * δ / S.mass

/-- The characteristic polynomial `(z² + Γ z + Ω²)((z + κ/2)² + δ²) + w`. -/
noncomputable def charPoly (z : ℂ) : ℂ :=
  (z ^ 2 + S.damping * z + S.freq ^ 2) * ((z + S.loss / 2) ^ 2 + δ ^ 2) + S.stiffness α₀ δ

/-- The light that goes with the motion `x = Re (x̂ e^{zt})` of the mirror. -/
noncomputable def drivenField (z xh : ℂ) (t : ℝ) : ℂ :=
  I * S.pull * α₀ / 2 * (xh * exp (z * t) / (z + S.loss / 2 - I * δ)
    + conj xh * exp (conj z * t) / (conj z + S.loss / 2 - I * δ))

/-- For `Re z > -κ/2` no denominator of the response vanishes. -/
theorem response_denom_ne_zero {z : ℂ} (hz : -(S.loss / 2) < z.re) (y : ℝ) :
    z + S.loss / 2 + I * y ≠ 0 := fun h => by
  have := congrArg re h
  simp only [add_re, div_ofNat_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero,
    sub_self, add_zero, zero_re] at this
  linarith

private theorem hasDerivAt_cexp_mul (z : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (z * s)) (z * exp (z * t)) t := by
  have h := ((hasDerivAt_id (t : ℂ)).const_mul z).cexp.comp_ofReal
  simpa [mul_comm] using h

/-- The driven light solves its equation. -/
theorem hasDerivAt_drivenField {z : ℂ} (h1 : z + S.loss / 2 - I * δ ≠ 0)
    (h2 : conj z + S.loss / 2 - I * δ ≠ 0) (xh : ℂ) (t : ℝ) :
    HasDerivAt (S.drivenField α₀ δ z xh)
      ((I * δ - S.loss / 2) * S.drivenField α₀ δ z xh t
        + I * S.pull * α₀ * (xh * exp (z * t)).re) t := by
  have h := ((((hasDerivAt_cexp_mul z t).const_mul xh).div_const
    (z + S.loss / 2 - I * δ)).add (((hasDerivAt_cexp_mul (conj z) t).const_mul
    (conj xh)).div_const (conj z + S.loss / 2 - I * δ))).const_mul (I * S.pull * α₀ / 2)
  have hc : conj (xh * exp (z * t)) = conj xh * exp (conj z * t) := by
    rw [map_mul, ← exp_conj, map_mul, conj_ofReal]
  have key : ∀ (w X : ℂ), w + S.loss / 2 - I * δ ≠ 0 →
      X * (w / (w + S.loss / 2 - I * δ))
        = (I * δ - S.loss / 2) * (X / (w + S.loss / 2 - I * δ)) + X := fun w X hw => by
    rw [mul_div_assoc', mul_div_assoc', div_add' _ _ _ hw]
    congr 1
    ring
  have k1 := key z (xh * exp (z * t)) h1
  have k2 := key (conj z) (conj xh * exp (conj z * t)) h2
  refine h.congr_deriv ?_
  rw [re_eq_add_conj, hc, drivenField]
  linear_combination (I * S.pull * α₀ / 2) * k1 + (I * S.pull * α₀ / 2) * k2

/-- **The force of the driven light** is `-m w x̂ e^{zt} / ((z + κ/2)² + δ²)`, real part. -/
theorem force_drivenField {z : ℂ} (hz : -(S.loss / 2) < z.re) (xh : ℂ) (t : ℝ) :
    S.hbar * S.pull * (2 * (conj α₀ * S.drivenField α₀ δ z xh t).re)
      = (-(S.mass * S.stiffness α₀ δ) / ((z + S.loss / 2) ^ 2 + δ ^ 2)
          * (xh * exp (z * t))).re := by
  have hz' : -(S.loss / 2) < (conj z).re := by rwa [conj_re]
  have d1 : z + S.loss / 2 - I * δ ≠ 0 := by
    simpa [sub_eq_add_neg] using S.response_denom_ne_zero hz (-δ)
  have d2 : z + S.loss / 2 + I * δ ≠ 0 := S.response_denom_ne_zero hz δ
  have d3 : conj z + S.loss / 2 - I * δ ≠ 0 := by
    simpa [sub_eq_add_neg] using S.response_denom_ne_zero hz' (-δ)
  have d4 : conj z + S.loss / 2 + I * δ ≠ 0 := S.response_denom_ne_zero hz' δ
  have e : (z + S.loss / 2) ^ 2 + δ ^ 2
      = (z + S.loss / 2 - I * δ) * (z + S.loss / 2 + I * δ) := by
    linear_combination (δ : ℂ) ^ 2 * I_sq
  have e' : (conj z + S.loss / 2) ^ 2 + δ ^ 2
      = (conj z + S.loss / 2 - I * δ) * (conj z + S.loss / 2 + I * δ) := by
    linear_combination (δ : ℂ) ^ 2 * I_sq
  set X := xh * exp (z * t) with hX
  set Y := conj xh * exp (conj z * t) with hY
  have hcX : conj X = Y := by rw [hX, hY, map_mul, ← exp_conj, map_mul, conj_ofReal]
  have hcY : conj Y = X := by rw [← hcX, conj_conj]
  set F : ℂ := -(S.mass * S.stiffness α₀ δ) / ((z + S.loss / 2) ^ 2 + δ ^ 2) * X with hF
  have hw : (S.mass : ℂ) * S.stiffness α₀ δ
      = 2 * S.hbar * S.pull ^ 2 * (α₀ * conj α₀) * δ := by
    have hm : (S.mass : ℂ) ≠ 0 := ofReal_ne_zero.2 S.mass_pos.ne'
    rw [mul_conj', stiffness]
    push_cast
    field_simp
  have hcF : conj F = -(S.mass * S.stiffness α₀ δ)
      / ((conj z + S.loss / 2) ^ 2 + δ ^ 2) * Y := by
    rw [hF]
    simp only [map_mul, map_add, map_div₀, map_neg, map_pow, map_ofNat, conj_ofReal, hcX]
  have hd : S.drivenField α₀ δ z xh t = I * S.pull * α₀ / 2
      * (X / (z + S.loss / 2 - I * δ) + Y / (conj z + S.loss / 2 - I * δ)) := rfl
  have hcd : conj (S.drivenField α₀ δ z xh t) = -(I * S.pull * conj α₀ / 2)
      * (Y / (conj z + S.loss / 2 + I * δ) + X / (z + S.loss / 2 + I * δ)) := by
    rw [hd]
    simp only [map_mul, map_add, map_sub, map_div₀, map_ofNat, conj_ofReal, conj_I, hcX, hcY,
      conj_conj, neg_mul, sub_neg_eq_add, neg_div]
  have diff : ∀ (w V : ℂ), w + S.loss / 2 - I * δ ≠ 0 → w + S.loss / 2 + I * δ ≠ 0 →
      V / (w + S.loss / 2 - I * δ) - V / (w + S.loss / 2 + I * δ)
        = 2 * I * δ * V / ((w + S.loss / 2 - I * δ) * (w + S.loss / 2 + I * δ)) :=
    fun w V hm hp => by
    rw [div_sub_div _ _ hm hp]
    congr 1
    ring
  -- both sides as half the sum with the conjugate
  have key : (S.hbar : ℂ) * S.pull * (conj α₀ * S.drivenField α₀ δ z xh t
      + conj (conj α₀ * S.drivenField α₀ δ z xh t)) = (F + conj F) / 2 := by
    rw [map_mul, conj_conj, hcd, hd, hcF, hF, hw, e, e']
    linear_combination (S.hbar * S.pull ^ 2 * I * (α₀ * conj α₀) / 2 : ℂ) * diff z X d1 d2
      + (S.hbar * S.pull ^ 2 * I * (α₀ * conj α₀) / 2 : ℂ) * diff (conj z) Y d3 d4
      + (S.hbar * S.pull ^ 2 * (α₀ * conj α₀) * δ
        * (X / ((z + S.loss / 2 - I * δ) * (z + S.loss / 2 + I * δ))
          + Y / ((conj z + S.loss / 2 - I * δ) * (conj z + S.loss / 2 + I * δ)))) * I_sq
  apply ofReal_injective
  rw [re_eq_add_conj F, ← key, add_conj]
  norm_cast

/-- **Every root of the characteristic polynomial with `Re z > -κ/2` is a motion**
`x = Re e^{zt}`. -/
theorem exists_motion_of_root {z : ℂ} (hroot : S.charPoly α₀ δ z = 0)
    (hz : -(S.loss / 2) < z.re) :
    ∃ c v, S.IsLinearMotion α₀ δ c (fun t => (exp (z * t)).re) v := by
  have hz' : -(S.loss / 2) < (conj z).re := by rwa [conj_re]
  have d1 : z + S.loss / 2 - I * δ ≠ 0 := by
    simpa [sub_eq_add_neg] using S.response_denom_ne_zero hz (-δ)
  have d2 : z + S.loss / 2 + I * δ ≠ 0 := S.response_denom_ne_zero hz δ
  have d3 : conj z + S.loss / 2 - I * δ ≠ 0 := by
    simpa [sub_eq_add_neg] using S.response_denom_ne_zero hz' (-δ)
  have hD : (z + S.loss / 2) ^ 2 + δ ^ 2 ≠ 0 := by
    rw [show (z + S.loss / 2) ^ 2 + δ ^ 2
      = (z + S.loss / 2 - I * δ) * (z + S.loss / 2 + I * δ) by
        linear_combination (δ : ℂ) ^ 2 * I_sq]
    exact mul_ne_zero d1 d2
  refine ⟨S.drivenField α₀ δ z 1, fun t => (z * exp (z * t)).re, ⟨fun t _ => ?_, fun t _ => ?_,
    fun t _ => ?_⟩⟩
  · refine (S.hasDerivAt_drivenField α₀ δ d1 d3 1 t).hasDerivWithinAt.congr_deriv ?_
    rw [one_mul]
  · exact (reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_cexp_mul z t)).hasDerivWithinAt
  · refine (reCLM.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_cexp_mul z t).const_mul z)).hasDerivWithinAt.congr_deriv ?_
    have hm := S.mass_pos.ne'
    rw [S.force_drivenField α₀ δ hz, one_mul, reCLM_apply]
    have e : z * (z * exp (z * t))
        = -((S.freq ^ 2 : ℝ) : ℂ) * exp (z * t) - (S.damping : ℂ) * (z * exp (z * t))
          + ((S.mass⁻¹ : ℝ) : ℂ) * (-(S.mass * S.stiffness α₀ δ)
            / ((z + S.loss / 2) ^ 2 + δ ^ 2) * exp (z * t)) := by
      have hm' : (S.mass : ℂ) ≠ 0 := ofReal_ne_zero.2 hm
      have h1 : ((S.mass⁻¹ : ℝ) : ℂ) * (-(S.mass * S.stiffness α₀ δ)
            / ((z + S.loss / 2) ^ 2 + δ ^ 2) * exp (z * t))
          = -(S.stiffness α₀ δ / ((z + S.loss / 2) ^ 2 + δ ^ 2)) * exp (z * t) := by
        rw [ofReal_inv, ← mul_assoc, neg_div, mul_neg, mul_div_assoc,
          inv_mul_cancel_left₀ hm']
      have h2 : (S.stiffness α₀ δ : ℂ) / ((z + S.loss / 2) ^ 2 + δ ^ 2)
          = -(z ^ 2 + S.damping * z + S.freq ^ 2) := by
        rw [div_eq_iff hD]
        unfold charPoly at hroot
        linear_combination hroot
      rw [h1, h2]
      push_cast
      ring
    rw [e]
    simp only [add_re, sub_re, neg_mul, neg_re, re_ofReal_mul]
    ring

/-! ### Decay -/

/-- All solutions of the linearized equations tend to zero. -/
def IsLinearlyStable : Prop :=
  ∀ (c : ℝ → ℂ) (x v : ℝ → ℝ), S.IsLinearMotion α₀ δ c x v →
    Tendsto c atTop (𝓝 0) ∧ Tendsto x atTop (𝓝 0) ∧ Tendsto v atTop (𝓝 0)

/-- The coefficients of the characteristic polynomial. -/
theorem charPoly_eq (z : ℂ) :
    S.charPoly α₀ δ z = z ^ 4 + (S.loss + S.damping : ℝ) * z ^ 3
      + (S.lorentzDenom δ + S.damping * S.loss + S.freq ^ 2 : ℝ) * z ^ 2
      + (S.damping * S.lorentzDenom δ + S.loss * S.freq ^ 2 : ℝ) * z
      + (S.freq ^ 2 * S.lorentzDenom δ + S.stiffness α₀ δ : ℝ) := by
  unfold charPoly lorentzDenom
  push_cast
  ring

/-- The force `F` of the light per mass of the mirror obeys
`F'' + κ F' + (κ²/4 + δ²) F + w x = 0`, and Newton's equation is `x'' = F - Γ x' - Ω² x`. -/
private theorem exists_force_of_isLinearMotion {c : ℝ → ℂ} {x v : ℝ → ℝ}
    (h : S.IsLinearMotion α₀ δ c x v) :
    ∃ F F' : ℝ → ℝ, (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt F (F' t) (Ici 0) t)
      ∧ (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt F'
        (-(S.loss * F' t) - S.lorentzDenom δ * F t - S.stiffness α₀ δ * x t) (Ici 0) t)
      ∧ ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt v
        (F t - S.damping * v t - S.freq ^ 2 * x t) (Ici 0) t := by
  have hre : ∀ {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}, HasDerivWithinAt f f' (Ici 0) t →
      HasDerivWithinAt (fun s => (f s).re) f'.re (Ici 0) t := fun hf =>
    reCLM.hasFDerivAt.comp_hasDerivWithinAt _ hf
  have him : ∀ {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}, HasDerivWithinAt f f' (Ici 0) t →
      HasDerivWithinAt (fun s => (f s).im) f'.im (Ici 0) t := fun hf =>
    imCLM.hasFDerivAt.comp_hasDerivWithinAt _ hf
  -- the two quadratures of the light and the force `h = x'' + Γ x' + Ω² x`
  set P : ℝ → ℝ := fun t => (conj α₀ * c t).re with hP
  set Q : ℝ → ℝ := fun t => (conj α₀ * c t).im with hQ
  have hs : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun t => conj α₀ * c t)
      ((I * δ - S.loss / 2) * (conj α₀ * c t) + I * ((S.pull * ‖α₀‖ ^ 2 * x t : ℝ) : ℂ))
      (Ici 0) t := fun t ht => by
    refine ((h.field t ht).const_mul (conj α₀)).congr_deriv ?_
    have : conj α₀ * α₀ = ((‖α₀‖ ^ 2 : ℝ) : ℂ) := by
      rw [conj_mul', ofReal_pow]
    push_cast at this ⊢
    linear_combination (I * S.pull * x t) * this
  have hPd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt P (-(S.loss / 2) * P t - δ * Q t) (Ici 0) t :=
    fun t ht => by
    refine (hre (hs t ht)).congr_deriv ?_
    simp only [hP, hQ, add_re, mul_re, sub_re, sub_im, mul_im, I_re, I_im, ofReal_re, ofReal_im,
      div_ofNat_re, div_ofNat_im]
    ring
  have hQd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt Q
      (δ * P t - S.loss / 2 * Q t + S.pull * ‖α₀‖ ^ 2 * x t) (Ici 0) t := fun t ht => by
    refine (him (hs t ht)).congr_deriv ?_
    simp only [hP, hQ, add_im, mul_re, sub_re, sub_im, mul_im, I_re, I_im, ofReal_re, ofReal_im,
      div_ofNat_re, div_ofNat_im]
    ring
  set a : ℝ := 2 * S.hbar * S.pull / S.mass with ha
  set H : ℝ → ℝ := fun t => a * P t with hH
  set H' : ℝ → ℝ := fun t => a * (-(S.loss / 2) * P t - δ * Q t) with hH'
  have hHd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt H (H' t) (Ici 0) t := fun t ht =>
    (hPd t ht).const_mul a
  have hH'd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt H'
      (-(S.loss * H' t) - S.lorentzDenom δ * H t - S.stiffness α₀ δ * x t) (Ici 0) t :=
    fun t ht => by
    refine ((((hPd t ht).const_mul (-(S.loss / 2))).sub ((hQd t ht).const_mul δ)).const_mul
      a).congr_deriv ?_
    have hw : S.stiffness α₀ δ = a * δ * (S.pull * ‖α₀‖ ^ 2) := by
      rw [stiffness, ha]
      ring
    rw [hw]
    simp only [hH, hH', lorentzDenom]
    ring
  refine ⟨H, H', hHd, hH'd, fun t ht => (h.newton t ht).congr_deriv ?_⟩
  simp only [hH, ha, hP]
  ring

private theorem tendsto_of_roots_neg
    (hroots : ∀ z : ℂ, S.charPoly α₀ δ z = 0 → z.re < 0) {c : ℝ → ℂ} {x v : ℝ → ℝ}
    (h : S.IsLinearMotion α₀ δ c x v) :
    Tendsto c atTop (𝓝 0) ∧ Tendsto x atTop (𝓝 0) ∧ Tendsto v atTop (𝓝 0) := by
  obtain ⟨p₁, q₁, p₂, q₂, e3, e2, e1, e0⟩ := exists_quadratic_factors_of_quartic
    (S.loss + S.damping) (S.lorentzDenom δ + S.damping * S.loss + S.freq ^ 2)
    (S.damping * S.lorentzDenom δ + S.loss * S.freq ^ 2)
    (S.freq ^ 2 * S.lorentzDenom δ + S.stiffness α₀ δ)
  have hfac : ∀ z : ℂ, S.charPoly α₀ δ z
      = (z ^ 2 + p₁ * z + q₁) * (z ^ 2 + p₂ * z + q₂) := fun z => by
    rw [charPoly_eq, e3, e2, e1, e0]
    push_cast
    ring
  have r1 : ∀ z : ℂ, z ^ 2 + p₁ * z + q₁ = 0 → z.re < 0 := fun z hz =>
    hroots z (by rw [hfac, hz, zero_mul])
  have r2 : ∀ z : ℂ, z ^ 2 + p₂ * z + q₂ = 0 → z.re < 0 := fun z hz =>
    hroots z (by rw [hfac, hz, mul_zero])
  -- the force of the light and the acceleration `A` of the mirror
  obtain ⟨H, H', hHd, hH'd, hvd⟩ := S.exists_force_of_isLinearMotion α₀ δ h
  set A : ℝ → ℝ := fun t => H t - S.damping * v t - S.freq ^ 2 * x t with hA
  have hAd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt A
      (H' t - S.damping * A t - S.freq ^ 2 * v t) (Ici 0) t := fun t ht =>
    ((hHd t ht).sub ((hvd t ht).const_mul _)).sub ((h.position t ht).const_mul _)
  -- `y = x'' + p₂ x' + q₂ x` solves the first factor
  set y : ℝ → ℝ := fun t => A t + p₂ * v t + q₂ * x t with hy
  set y' : ℝ → ℝ := fun t => H' t - S.damping * A t - S.freq ^ 2 * v t + p₂ * A t + q₂ * v t
    with hy'
  have hyd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y (y' t) (Ici 0) t := fun t ht =>
    ((hAd t ht).add ((hvd t ht).const_mul p₂)).add ((h.position t ht).const_mul q₂)
  have hy'd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y' (0 - p₁ * y' t - q₁ * y t) (Ici 0) t :=
    fun t ht => by
    refine (((((hH'd t ht).sub ((hAd t ht).const_mul _)).sub ((hvd t ht).const_mul _)).add
      ((hAd t ht).const_mul p₂)).add ((hvd t ht).const_mul q₂)).congr_deriv ?_
    have hHA : H t = A t + S.damping * v t + S.freq ^ 2 * x t := by
      simp only [hA]
      ring
    simp only [hy, hy', hHA]
    linear_combination (-(H' t - S.damping * A t - S.freq ^ 2 * v t)) * e3 - A t * e2
      - v t * e1 - x t * e0
  have hy0 := (tendsto_zero_of_forced_second_order_real r1 (f := fun _ => 0) hyd hy'd
    tendsto_const_nhds).1
  have hxv := tendsto_zero_of_forced_second_order_real r2 (f := y) h.position
    (fun t ht => (hvd t ht).congr_deriv (by simp only [hy, hA]; ring)) hy0
  refine ⟨?_, hxv⟩
  have hdec : (I * δ - S.loss / 2 : ℂ).re < 0 := by
    simp only [sub_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self,
      div_ofNat_re, ofReal_re, zero_sub]
    linarith [S.loss_pos]
  refine tendsto_zero_of_forced hdec h.field ?_
  have hx : Tendsto (fun t => (x t : ℂ)) atTop (𝓝 0) :=
    (continuous_ofReal.tendsto' _ _ ofReal_zero).comp hxv.1
  have := hx.const_mul (I * S.pull * α₀)
  rwa [mul_zero] at this

/-- **Stability of the stationary state means that all roots have negative real parts.** -/
theorem isLinearlyStable_iff_roots :
    S.IsLinearlyStable α₀ δ ↔ ∀ z : ℂ, S.charPoly α₀ δ z = 0 → z.re < 0 := by
  refine ⟨fun hs z hz => ?_, fun hr c x v h => S.tendsto_of_roots_neg α₀ δ hr h⟩
  by_contra hre
  rw [not_lt] at hre
  obtain ⟨c, v, h⟩ := S.exists_motion_of_root α₀ δ hz (by linarith [S.loss_pos])
  have hx := (hs _ _ _ h).2.1
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 hx 1 one_pos
  -- a time after `T` at which the phase is a multiple of `2π`
  obtain ⟨t, htT, ht0, n, hn⟩ : ∃ t, T ≤ t ∧ 0 ≤ t ∧ ∃ n : ℤ, z.im * t = n * (2 * Real.pi) := by
    by_cases hi : z.im = 0
    · exact ⟨max T 0, le_max_left _ _, le_max_right _ _, 0, by simp [hi]⟩
    · have hP : 0 < 2 * Real.pi / |z.im| := div_pos Real.two_pi_pos (abs_pos.2 hi)
      obtain ⟨n, hn⟩ := exists_nat_ge (max T 0 / (2 * Real.pi / |z.im|))
      rw [div_le_iff₀ hP] at hn
      refine ⟨n * (2 * Real.pi / |z.im|), (le_max_left _ _).trans hn,
        (le_max_right _ _).trans hn, ?_⟩
      rcases lt_or_gt_of_ne hi with hneg | hpos
      · refine ⟨-n, ?_⟩
        rw [abs_of_neg hneg]
        push_cast
        field_simp
      · refine ⟨n, ?_⟩
        rw [abs_of_pos hpos]
        push_cast
        field_simp
  have h1 := hT t htT
  rw [dist_zero_right] at h1
  have e : (exp (z * t)).re = Real.exp (z.re * t) := by
    rw [exp_re, re_mul_ofReal, im_mul_ofReal, hn, Real.cos_int_mul_two_pi, mul_one]
  rw [e, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
  exact h1.not_ge (Real.one_le_exp (mul_nonneg hre ht0))

end PhysicsMath.Optics.Optomechanics.Setup
