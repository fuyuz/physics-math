module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhysicsMath.Mathematics.ArsinhGrowth
public import PhysicsMath.QuantumFieldTheory.ParticleCreation.Modes

/-!
# How many quanta a change of the frequency creates

A mode that is in the vacuum while its frequency is `ω₁` contains, after a change to `ω₂`,
`N = |β|²` quanta. For a sudden change `N = (ω₁ - ω₂)² / (4 ω₁ ω₂)`. For every continuously
differentiable `ω` the amplitudes obey the equations of Bogoliubov,
`α' = (ω'/2ω) e^(2iθ) β`, `β' = (ω'/2ω) e^(-2iθ) α`, `θ = ∫ω`, so that
`|β| ≤ sinh (½ ∫ |ω'|/ω)`: slow changes create few quanta. For a monotone change the bound is the
value of the sudden change, and it is attained in the limit of a short transition.

## Physical assumptions
Those of `Modes.lean`: the quantized mode is a harmonic oscillator in the vacuum of the early
times; the external field `ω(t)` is given and not changed by the particles (an input).

## Main definitions
- `suddenFrequency ω₁ ω₂`, `suddenMode ω₁ ω₂`, `suddenModeDeriv ω₁ ω₂`
- `bogoliubovAlpha`, `bogoliubovBeta`

## Main results
- `createdNumber_sudden`, `isModeSolution_suddenMode`
- `hasDerivAt_bogoliubovAlpha`, `hasDerivAt_bogoliubovBeta`
- `sqrt_createdNumber_le_sinh_integral`, `sqrt_createdNumber_le_sinh_integral_univ`
- `createdNumber_le_of_monotone`, `tendsto_createdNumber_sudden`

## References
- L. Parker, *Quantized Fields and Particle Creation in Expanding Universes. I*, Phys. Rev. 183,
  1057 (1969)
-/

@[expose] public section

open Complex MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped ComplexConjugate Topology

namespace PhysicsMath.QuantumFieldTheory.ParticleCreation

variable {w w₁ w₂ : ℝ} {x y : ℂ}

/-- The vacuum of the frequency `w`: if no quantum is present, `y = -i w x` and `|x|² = 1/(2w)`. -/
theorem vacuum_data (hw : 0 < w) (h : x * conj y - conj x * y = I)
    (h0 : createdNumber w x y = 0) : y = -(I * w) * x ∧ ‖x‖ ^ 2 = 1 / (2 * w) := by
  have hy : y = -(I * w) * x := by
    rw [createdNumber, sq_eq_zero_iff, norm_eq_zero, negativeAmplitude, div_eq_zero_iff] at h0
    have h1 := h0.resolve_right
      (ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 2 * w)).ne')
    linear_combination I * h1 + y * I_mul_I
  refine ⟨hy, ?_⟩
  have h1 := energy_eq_createdNumber hw h
  have h2 : ‖y‖ = w * ‖x‖ := by
    rw [hy, norm_mul, norm_neg, norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg hw.le]
  rw [h0, h2] at h1
  field_simp at h1 ⊢
  linear_combination h1

/-- In the vacuum of the frequency `w₁`, the number of quanta counted at the frequency `w₂` is
`(w₂ - w₁)² / (4 w₁ w₂)`. -/
theorem createdNumber_of_vacuum (h₁ : 0 < w₁) (h₂ : 0 < w₂) (h : x * conj y - conj x * y = I)
    (h0 : createdNumber w₁ x y = 0) :
    createdNumber w₂ x y = (w₂ - w₁) ^ 2 / (4 * w₁ * w₂) := by
  obtain ⟨hy, hx⟩ := vacuum_data h₁ h h0
  have e : (w₂ : ℂ) * x - I * y = ((w₂ - w₁ : ℝ) : ℂ) * x := by
    rw [hy]
    push_cast
    linear_combination (w₁ : ℂ) * x * I_mul_I
  rw [createdNumber_eq h₂, e, norm_mul, norm_real, mul_pow, Real.norm_eq_abs, sq_abs, hx]
  field_simp
  ring

/-! ### A sudden change -/

/-- The frequency `ω₁` until the time `0` and `ω₂` afterwards. -/
noncomputable def suddenFrequency (w₁ w₂ t : ℝ) : ℝ := if t ≤ 0 then w₁ else w₂

/-- The mode function `f₁` before the change and `α f₂ + β f̄₂` after it, with
`α = (ω₂ + ω₁)/(2√(ω₁ω₂))`, `β = (ω₂ - ω₁)/(2√(ω₁ω₂))`. -/
noncomputable def suddenMode (w₁ w₂ t : ℝ) : ℂ :=
  if t ≤ 0 then planeMode w₁ t
  else ((w₂ + w₁) / (2 * √(w₁ * w₂)) : ℝ) * planeMode w₂ t
    + ((w₂ - w₁) / (2 * √(w₁ * w₂)) : ℝ) * conj (planeMode w₂ t)

/-- The derivative of `suddenMode`. -/
noncomputable def suddenModeDeriv (w₁ w₂ t : ℝ) : ℂ :=
  if t ≤ 0 then -(I * w₁) * planeMode w₁ t
  else -(I * w₂) * (((w₂ + w₁) / (2 * √(w₁ * w₂)) : ℝ) * planeMode w₂ t
    - ((w₂ - w₁) / (2 * √(w₁ * w₂)) : ℝ) * conj (planeMode w₂ t))

private theorem planeMode_zero (w : ℝ) : planeMode w 0 = ((√(2 * w) : ℝ) : ℂ)⁻¹ := by
  rw [planeMode, phasedWave, mul_zero, ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_div]

/-- **The mode function of a sudden change** solves the equation, with a continuous derivative. -/
theorem isModeSolution_suddenMode (h₁ : 0 < w₁) (h₂ : 0 < w₂) :
    IsModeSolution (suddenFrequency w₁ w₂) (suddenMode w₁ w₂) (suddenModeDeriv w₁ w₂) := by
  set a : ℂ := (((w₂ + w₁) / (2 * √(w₁ * w₂)) : ℝ) : ℂ) with ha
  set b : ℂ := (((w₂ - w₁) / (2 * √(w₁ * w₂)) : ℝ) : ℂ) with hb
  have hf₁ := (isModeSolution_planeMode h₁).toIsSecondOrderSolution
  have hf₂ := (isModeSolution_planeMode h₂).toIsSecondOrderSolution
  have hc := hf₂.map (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hg := (hf₂.map (ContinuousLinearMap.mul ℝ ℂ a)).add
    (hc.map (ContinuousLinearMap.mul ℝ ℂ b))
  have hs₁ : ((√(2 * w₁) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 2 * w₁)).ne'
  have hs₂ : ((√(2 * w₂) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 2 * w₂)).ne'
  -- the two relations of continuity
  have hsq : √(2 * w₂) = √(2 * w₁) * (w₂ / √(w₁ * w₂)) := by
    have e : √(2 * w₁) * w₂ = √(2 * w₂) * √(w₁ * w₂) := by
      have h2w : (0 : ℝ) ≤ 2 * w₁ := by positivity
      rw [← Real.sqrt_mul (show (0 : ℝ) ≤ 2 * w₂ by positivity),
        show 2 * w₂ * (w₁ * w₂) = 2 * w₁ * w₂ ^ 2 by ring,
        Real.sqrt_mul h2w, Real.sqrt_sq h₂.le]
    rw [mul_div_assoc', e, mul_div_cancel_right₀ _ (Real.sqrt_pos.2 (mul_pos h₁ h₂)).ne']
  have hr : (√(w₁ * w₂) : ℝ) ≠ 0 := (Real.sqrt_pos.2 (mul_pos h₁ h₂)).ne'
  have hrC : ((√(w₁ * w₂) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hr
  have h₂C : (w₂ : ℂ) ≠ 0 := ofReal_ne_zero.2 h₂.ne'
  have h0 : planeMode w₁ 0 = a * planeMode w₂ 0 + b * conj (planeMode w₂ 0) := by
    rw [planeMode_zero, planeMode_zero, map_inv₀, conj_ofReal, hsq, ha, hb]
    push_cast
    field_simp
    ring
  have h1 : -(I * w₁) * planeMode w₁ 0
      = -(I * w₂) * (a * planeMode w₂ 0 - b * conj (planeMode w₂ 0)) := by
    rw [planeMode_zero, planeMode_zero, map_inv₀, conj_ofReal, hsq, ha, hb]
    push_cast
    field_simp
    ring
  have hglue := hf₁.glue hg (c := 0) (by
      simpa only [Pi.add_apply, ContinuousLinearMap.mul_apply', ContinuousLinearEquiv.coe_coe,
        conjCLE_apply] using h0) (by
      simp only [Pi.add_apply, ContinuousLinearMap.mul_apply', ContinuousLinearEquiv.coe_coe,
        conjCLE_apply, map_mul, map_neg, conj_I, conj_ofReal]
      linear_combination h1)
  have eq : (Iic (0 : ℝ)).piecewise (fun _ => -w₁ ^ 2) (fun _ => -w₂ ^ 2)
      = fun t => -suddenFrequency w₁ w₂ t ^ 2 := by
    funext t
    by_cases ht : t ≤ 0
    · rw [piecewise_eq_of_mem _ _ _ (mem_Iic.2 ht), suddenFrequency, ite_eq_left ht]
    · rw [piecewise_eq_of_notMem _ _ _ (notMem_Iic.2 (not_le.1 ht)), suddenFrequency,
        ite_eq_right ht]
  have hsol : IsSecondOrderSolution (fun t => -suddenFrequency w₁ w₂ t ^ 2)
      (suddenMode w₁ w₂) (suddenModeDeriv w₁ w₂) := by
    rw [eq] at hglue
    have eψ : suddenMode w₁ w₂ = fun t => if t ≤ 0 then planeMode w₁ t
        else (ContinuousLinearMap.mul ℝ ℂ a ∘ planeMode w₂
          + ContinuousLinearMap.mul ℝ ℂ b ∘ (conj ∘ planeMode w₂)) t := by
      funext t
      rfl
    have eφ : suddenModeDeriv w₁ w₂ = fun t => if t ≤ 0 then -(I * w₁) * planeMode w₁ t
        else (ContinuousLinearMap.mul ℝ ℂ a ∘ (fun t => -(I * w₂) * planeMode w₂ t)
          + ContinuousLinearMap.mul ℝ ℂ b ∘ (conj ∘ fun t => -(I * w₂) * planeMode w₂ t)) t := by
      funext t
      simp only [suddenModeDeriv, Pi.add_apply, Function.comp_apply,
        ContinuousLinearMap.mul_apply', map_mul, map_neg, conj_I, conj_ofReal, ← ha, ← hb]
      congr 1
      ring
    rw [eψ, eφ]
    exact hglue
  refine isModeSolution_of_wronskian_at hsol (t₀ := 0) ?_
  simpa only [suddenMode, suddenModeDeriv, le_refl, ite_true]
    using (isModeSolution_planeMode h₁).wronskian 0

theorem createdNumber_suddenMode_zero (h₁ : 0 < w₁) :
    createdNumber w₁ (suddenMode w₁ w₂ 0) (suddenModeDeriv w₁ w₂ 0) = 0 := by
  rw [createdNumber_eq h₁, suddenMode, suddenModeDeriv, ite_eq_left le_rfl, ite_eq_left le_rfl]
  have e : (w₁ : ℂ) * planeMode w₁ 0 - I * (-(I * w₁) * planeMode w₁ 0) = 0 := by
    linear_combination (w₁ : ℂ) * planeMode w₁ 0 * I_mul_I
  rw [e, norm_zero, zero_pow two_ne_zero, zero_div]

/-- **A sudden change of the frequency** from `ω₁` to `ω₂` creates
`N = (ω₂ - ω₁)² / (4 ω₁ ω₂)` quanta, in every solution that is in the vacuum at the time `0`. -/
theorem createdNumber_sudden (h₁ : 0 < w₁) (h₂ : 0 < w₂) {q p : ℝ → ℂ}
    (h : IsModeSolution (suddenFrequency w₁ w₂) q p) (h0 : createdNumber w₁ (q 0) (p 0) = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    createdNumber w₂ (q t) (p t) = (w₂ - w₁) ^ 2 / (4 * w₁ * w₂) := by
  rw [h.createdNumber_eq_of_const h₂ ht fun s hs => ?_]
  · exact createdNumber_of_vacuum h₁ h₂ (h.wronskian 0) h0
  · rw [suddenFrequency, ite_eq_right (not_le.2 hs.1)]

/-! ### A smooth change: the equations of Bogoliubov -/

/-- The phase `θ(t) = ∫₀ᵗ ω`. -/
noncomputable def modePhase (ω : ℝ → ℝ) (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, ω u

/-- The amplitude `α(t)` of the positive frequency, relative to the wave with the phase `∫ω`. -/
noncomputable def bogoliubovAlpha (ω : ℝ → ℝ) (q p : ℝ → ℂ) (t : ℝ) : ℂ :=
  cexp (I * modePhase ω t) * positiveAmplitude (ω t) (q t) (p t)

/-- The amplitude `β(t)` of the negative frequency, relative to the wave with the phase `∫ω`. -/
noncomputable def bogoliubovBeta (ω : ℝ → ℝ) (q p : ℝ → ℂ) (t : ℝ) : ℂ :=
  cexp (-(I * modePhase ω t)) * negativeAmplitude (ω t) (q t) (p t)

section Smooth

variable {ω ω' : ℝ → ℝ} {q p : ℝ → ℂ}

private theorem hasDerivAt_amplitude (hω : ∀ t, HasDerivAt ω (ω' t) t) (hpos : ∀ t, 0 < ω t)
    (h : IsModeSolution ω q p) (σ : ℂ) (hσ : σ ^ 2 = 1) (t : ℝ) :
    HasDerivAt (fun t => (ω t * q t + σ * I * p t) / (√(2 * ω t) : ℝ))
      ((ω' t / (2 * ω t) : ℝ) * ((ω t * q t - σ * I * p t) / (√(2 * ω t) : ℝ))
        - σ * I * ω t * ((ω t * q t + σ * I * p t) / (√(2 * ω t) : ℝ))) t := by
  have hc : Continuous ω := continuous_iff_continuousAt.2 fun t => (hω t).continuousAt
  have hp := h.toIsSecondOrderSolution.hasDerivAt_deriv (hc.pow 2).neg t
  have h2 : (0 : ℝ) < 2 * ω t := mul_pos two_pos (hpos t)
  have hs := (((hω t).const_mul 2).sqrt h2.ne').ofReal_comp
  have hs0 : ((√(2 * ω t) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 h2).ne'
  have hsq : ((√(2 * ω t) : ℝ) : ℂ) ^ 2 = 2 * ω t := by
    rw [← ofReal_pow, Real.sq_sqrt h2.le]
    push_cast
    ring
  have hw : (ω t : ℂ) ≠ 0 := ofReal_ne_zero.2 (hpos t).ne'
  refine (((((hω t).ofReal_comp.mul (h.hasDerivAt t))).add (hp.const_mul (σ * I))).div hs
    hs0).congr_deriv ?_
  simp only [Pi.add_apply, Pi.mul_apply, real_smul]
  push_cast
  field_simp
  rw [hsq]
  linear_combination (4 * (ω t : ℂ) ^ 3 * p t * σ ^ 2) * I_mul_I
    - (4 * (ω t : ℂ) ^ 3 * p t) * hσ

private theorem hasDerivAt_positive (hω : ∀ t, HasDerivAt ω (ω' t) t) (hpos : ∀ t, 0 < ω t)
    (h : IsModeSolution ω q p) (t : ℝ) :
    HasDerivAt (fun t => positiveAmplitude (ω t) (q t) (p t))
      ((ω' t / (2 * ω t) : ℝ) * negativeAmplitude (ω t) (q t) (p t)
        - I * ω t * positiveAmplitude (ω t) (q t) (p t)) t := by
  have := hasDerivAt_amplitude hω hpos h 1 (one_pow 2) t
  simpa only [one_mul, positiveAmplitude, negativeAmplitude] using this

private theorem hasDerivAt_negative (hω : ∀ t, HasDerivAt ω (ω' t) t) (hpos : ∀ t, 0 < ω t)
    (h : IsModeSolution ω q p) (t : ℝ) :
    HasDerivAt (fun t => negativeAmplitude (ω t) (q t) (p t))
      ((ω' t / (2 * ω t) : ℝ) * positiveAmplitude (ω t) (q t) (p t)
        + I * ω t * negativeAmplitude (ω t) (q t) (p t)) t := by
  have := hasDerivAt_amplitude hω hpos h (-1) (by ring) t
  simpa only [neg_one_mul, neg_mul, one_mul, sub_neg_eq_add, ← sub_eq_add_neg, positiveAmplitude,
    negativeAmplitude] using this

private theorem hasDerivAt_phaseFactor (hω : ∀ t, HasDerivAt ω (ω' t) t) (σ : ℂ) (t : ℝ) :
    HasDerivAt (fun t => cexp (σ * I * modePhase ω t))
      (σ * I * ω t * cexp (σ * I * modePhase ω t)) t := by
  have hc : Continuous ω := continuous_iff_continuousAt.2 fun t => (hω t).continuousAt
  have h : HasDerivAt (modePhase ω) (ω t) t := (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  exact ((h.ofReal_comp.const_mul (σ * I)).cexp).congr_deriv (by ring)

/-- **The first equation of Bogoliubov**: `α' = (ω'/2ω) e^(2iθ) β`. -/
theorem hasDerivAt_bogoliubovAlpha (hω : ∀ t, HasDerivAt ω (ω' t) t) (hpos : ∀ t, 0 < ω t)
    (h : IsModeSolution ω q p) (t : ℝ) :
    HasDerivAt (bogoliubovAlpha ω q p)
      ((ω' t / (2 * ω t) : ℝ) * cexp (2 * I * modePhase ω t) * bogoliubovBeta ω q p t) t := by
  have hf := hasDerivAt_phaseFactor hω 1 t
  simp only [one_mul] at hf
  refine (hf.mul (hasDerivAt_positive hω hpos h t)).congr_deriv ?_
  have e : cexp (2 * I * modePhase ω t) * cexp (-(I * modePhase ω t))
      = cexp (I * modePhase ω t) := by
    rw [← Complex.exp_add]
    ring_nf
  rw [bogoliubovBeta, ← e]
  ring

/-- **The second equation of Bogoliubov**: `β' = (ω'/2ω) e^(-2iθ) α`. -/
theorem hasDerivAt_bogoliubovBeta (hω : ∀ t, HasDerivAt ω (ω' t) t) (hpos : ∀ t, 0 < ω t)
    (h : IsModeSolution ω q p) (t : ℝ) :
    HasDerivAt (bogoliubovBeta ω q p)
      ((ω' t / (2 * ω t) : ℝ) * cexp (-(2 * I * modePhase ω t)) * bogoliubovAlpha ω q p t) t := by
  have hf := hasDerivAt_phaseFactor hω (-1) t
  simp only [neg_mul, one_mul] at hf
  refine (hf.mul (hasDerivAt_negative hω hpos h t)).congr_deriv ?_
  have e : cexp (-(2 * I * modePhase ω t)) * cexp (I * modePhase ω t)
      = cexp (-(I * modePhase ω t)) := by
    rw [← Complex.exp_add]
    ring_nf
  rw [bogoliubovAlpha, ← e]
  ring

theorem norm_bogoliubovBeta_sq (q p : ℝ → ℂ) (t : ℝ) :
    ‖bogoliubovBeta ω q p t‖ ^ 2 = createdNumber (ω t) (q t) (p t) := by
  rw [bogoliubovBeta, norm_mul, mul_comm I, ← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I,
    one_mul, createdNumber]

/-- **The bound on the number of created quanta**: a mode that is in the vacuum at the time `a`
has `|β| ≤ sinh (½ ∫_a^b |ω'|/ω)` at the time `b`. -/
theorem sqrt_createdNumber_le_sinh_integral (hω : ∀ t, HasDerivAt ω (ω' t) t)
    (hω' : Continuous ω') (hpos : ∀ t, 0 < ω t) (h : IsModeSolution ω q p) {a b : ℝ}
    (hab : a ≤ b) (h0 : createdNumber (ω a) (q a) (p a) = 0) :
    √(createdNumber (ω b) (q b) (p b)) ≤ Real.sinh ((∫ t in a..b, |ω' t| / ω t) / 2) := by
  have hc : Continuous ω := continuous_iff_continuousAt.2 fun t => (hω t).continuousAt
  set n := fun t => createdNumber (ω t) (q t) (p t) with hn
  set k := fun t => |ω' t| / (2 * ω t) with hk
  have hkc : Continuous k :=
    hω'.abs.div (continuous_const.mul hc) fun t => (mul_pos two_pos (hpos t)).ne'
  set B := fun t => negativeAmplitude (ω t) (q t) (p t) with hB
  set A := fun t => positiveAmplitude (ω t) (q t) (p t) with hA
  have hd : ∀ t, HasDerivAt n (2 * (ω' t / (2 * ω t)) * (A t * conj (B t)).re) t := fun t => by
    have hBd := hasDerivAt_negative hω hpos h t
    have h1 := hBd.norm_sq
    refine h1.congr_deriv ?_
    rw [Complex.inner]
    have e : ((ω' t / (2 * ω t) : ℝ) * A t + I * ω t * B t) * conj (B t)
        = (ω' t / (2 * ω t) : ℝ) * (A t * conj (B t)) + (ω t * ‖B t‖ ^ 2 : ℝ) * I := by
      push_cast
      rw [← mul_conj']
      ring
    change 2 * (((ω' t / (2 * ω t) : ℝ) * A t + I * ω t * B t) * conj (B t)).re = _
    rw [e, add_re, re_ofReal_mul, re_ofReal_mul, I_re, mul_zero, add_zero, mul_assoc]
  have hle : ∀ t, 2 * (ω' t / (2 * ω t)) * (A t * conj (B t)).re
      ≤ 2 * k t * √(n t * (1 + n t)) := by
    intro t
    have hAB : ‖A t‖ ^ 2 = 1 + n t := by
      have := normSq_positiveAmplitude_sub (hpos t) (h.wronskian t)
      simp only [hA, hn]
      linarith
    have hnorm : ‖A t * conj (B t)‖ = √(n t * (1 + n t)) := by
      rw [norm_mul, norm_conj, ← Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        mul_pow, hAB, mul_comm (1 + n t)]
      rfl
    have habs : |ω' t / (2 * ω t)| = k t := by
      rw [abs_div, abs_of_pos (mul_pos two_pos (hpos t))]
    rw [← hnorm, ← habs]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left (abs_re_le_norm _) (by positivity)
  have := sqrt_le_sinh_integral hd hkc
    (fun t => div_nonneg (abs_nonneg _) (mul_pos two_pos (hpos t)).le)
    (fun t => createdNumber_nonneg _ _ _) hle hab h0
  have e : ∫ t in a..b, k t = (∫ t in a..b, |ω' t| / ω t) / 2 := by
    rw [← intervalIntegral.integral_div]
    exact intervalIntegral.integral_congr fun t _ => by rw [hk, div_div, mul_comm]
  rwa [e] at this

/-- The bound with the integral over all times, for a mode in the vacuum at an early time: it holds
if `|ω'|/ω` is integrable, in particular if `ω` is constant for early and late times. -/
theorem sqrt_createdNumber_le_sinh_integral_univ (hω : ∀ t, HasDerivAt ω (ω' t) t)
    (hω' : Continuous ω') (hpos : ∀ t, 0 < ω t) (h : IsModeSolution ω q p)
    (hi : Integrable fun t => |ω' t| / ω t) {a b : ℝ} (hab : a ≤ b)
    (h0 : createdNumber (ω a) (q a) (p a) = 0) :
    √(createdNumber (ω b) (q b) (p b)) ≤ Real.sinh ((∫ t, |ω' t| / ω t) / 2) := by
  refine (sqrt_createdNumber_le_sinh_integral hω hω' hpos h hab h0).trans
    (Real.sinh_le_sinh.2 (div_le_div_of_nonneg_right ?_ zero_le_two))
  rw [intervalIntegral.integral_of_le hab]
  exact setIntegral_le_integral hi (Eventually.of_forall fun t =>
    div_nonneg (abs_nonneg _) (hpos t).le)

/-- **A monotone change creates at most as many quanta as the sudden one**:
`N ≤ (ω(b) - ω(a))² / (4 ω(a) ω(b))`. -/
theorem createdNumber_le_of_monotone (hω : ∀ t, HasDerivAt ω (ω' t) t) (hω' : Continuous ω')
    (hpos : ∀ t, 0 < ω t) (hmono : (∀ t, 0 ≤ ω' t) ∨ ∀ t, ω' t ≤ 0)
    (h : IsModeSolution ω q p) {a b : ℝ} (hab : a ≤ b)
    (h0 : createdNumber (ω a) (q a) (p a) = 0) :
    createdNumber (ω b) (q b) (p b) ≤ (ω b - ω a) ^ 2 / (4 * ω a * ω b) := by
  have hc : Continuous ω := continuous_iff_continuousAt.2 fun t => (hω t).continuousAt
  have hint : ∫ t in a..b, ω' t / ω t = Real.log (ω b) - Real.log (ω a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hω t).log (hpos t).ne')
      ((hω'.div hc fun t => (hpos t).ne').intervalIntegrable _ _)
  have habs : ∫ t in a..b, |ω' t| / ω t = |Real.log (ω b) - Real.log (ω a)| := by
    rcases hmono with hm | hm
    · have e : ∫ t in a..b, |ω' t| / ω t = ∫ t in a..b, ω' t / ω t :=
        intervalIntegral.integral_congr fun t _ => by simp only [abs_of_nonneg (hm t)]
      have hnn : 0 ≤ ∫ t in a..b, ω' t / ω t :=
        intervalIntegral.integral_nonneg hab fun t _ => div_nonneg (hm t) (hpos t).le
      rw [e, ← hint, abs_of_nonneg hnn]
    · have e : ∫ t in a..b, |ω' t| / ω t = -∫ t in a..b, ω' t / ω t := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun t _ => by
          simp only [abs_of_nonpos (hm t), neg_div]
      have hnn : 0 ≤ ∫ t in a..b, |ω' t| / ω t :=
        intervalIntegral.integral_nonneg hab fun t _ => div_nonneg (abs_nonneg _) (hpos t).le
      rw [← hint, ← abs_neg, ← e, abs_of_nonneg hnn]
  have hs := sqrt_createdNumber_le_sinh_integral hω hω' hpos h hab h0
  rw [habs] at hs
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
  rw [Real.sq_sqrt (createdNumber_nonneg _ _ _)] at hsq
  refine hsq.trans_eq ?_
  -- `sinh² (½ |log (ω₂/ω₁)|) = (ω₂ - ω₁)² / (4 ω₁ ω₂)`
  set L := Real.log (ω b) - Real.log (ω a) with hL
  have he : Real.exp L = ω b / ω a := by
    rw [hL, Real.exp_sub, Real.exp_log (hpos b), Real.exp_log (hpos a)]
  have h2 : Real.sinh (|L| / 2) ^ 2 = Real.sinh (L / 2) ^ 2 := by
    rcases abs_choice L with hL' | hL' <;> rw [hL']
    rw [neg_div, Real.sinh_neg, neg_sq]
  have h3 : Real.sinh (L / 2) ^ 2 = (Real.exp L + (Real.exp L)⁻¹ - 2) / 4 := by
    have h4 : Real.exp L = Real.exp (L / 2) ^ 2 := by
      rw [sq, ← Real.exp_add, add_halves]
    rw [Real.sinh_eq, h4, Real.exp_neg]
    field_simp
    ring
  have ha := (hpos a).ne'
  have hb := (hpos b).ne'
  rw [h2, h3, he]
  field_simp
  ring

end Smooth

/-- **The sudden approximation**: for monotone changes from `ω₁` to `ω₂` during times `ε → 0`, of
a mode that is in the vacuum before, the number of quanta tends to `(ω₂ - ω₁)² / (4 ω₁ ω₂)`, the
upper bound of `createdNumber_le_of_monotone`. -/
theorem tendsto_createdNumber_sudden {ι : Type*} {l : Filter ι} (h₁ : 0 < w₁) (h₂ : 0 < w₂)
    {ω ω' : ι → ℝ → ℝ} {q p : ι → ℝ → ℂ} {ε : ι → ℝ} (hε : Tendsto ε l (𝓝 0))
    (hε0 : ∀ i, 0 ≤ ε i) (hω : ∀ i t, HasDerivAt (ω i) (ω' i t) t)
    (hω' : ∀ i, Continuous (ω' i)) (hpos : ∀ i t, 0 < ω i t)
    (hmono : ∀ i, (∀ t, 0 ≤ ω' i t) ∨ ∀ t, ω' i t ≤ 0) (ha : ∀ i, ω i 0 = w₁)
    (hb : ∀ i, ω i (ε i) = w₂) (h : ∀ i, IsModeSolution (ω i) (q i) (p i))
    (h0 : ∀ i, createdNumber w₁ (q i 0) (p i 0) = 0) :
    Tendsto (fun i => createdNumber w₂ (q i (ε i)) (p i (ε i))) l
      (𝓝 ((w₂ - w₁) ^ 2 / (4 * w₁ * w₂))) := by
  set m := min w₁ w₂ with hm
  set M := max w₁ w₂ with hM
  have hm0 : 0 < m := lt_min h₁ h₂
  have hM0 : 0 < M := h₁.trans_le (le_max_left _ _)
  set N := (M - m) ^ 2 / (4 * m ^ 2) with hN
  set C := 2 * M * (N + 1 / 2) with hC
  have hC0 : 0 ≤ C := by positivity
  set D := √C + M ^ 2 * (√C / m) with hD
  -- uniform bounds on the interval of the change
  have hbound : ∀ i, ∀ t ∈ Icc 0 (ε i), ‖p i t‖ ≤ √C ∧ ‖q i t‖ ≤ √C / m := by
    intro i t ht
    have hmon : Monotone (ω i) ∨ Antitone (ω i) := (hmono i).imp
      (fun hm => monotone_of_hasDerivAt_nonneg (hω i) hm)
      (fun hm => antitone_of_hasDerivAt_nonpos (hω i) hm)
    have hω_mem : m ≤ ω i t ∧ ω i t ≤ M := by
      rcases hmon with hmon | hmon
      · have h3 := hmon ht.1
        have h4 := hmon ht.2
        rw [ha] at h3
        rw [hb] at h4
        exact ⟨(min_le_left _ _).trans h3, h4.trans (le_max_right _ _)⟩
      · have h3 := hmon ht.1
        have h4 := hmon ht.2
        rw [ha] at h3
        rw [hb] at h4
        exact ⟨(min_le_right _ _).trans h4, h3.trans (le_max_left _ _)⟩
    have hn : createdNumber (ω i t) (q i t) (p i t) ≤ N := by
      refine (createdNumber_le_of_monotone (hω i) (hω' i) (hpos i) (hmono i) (h i) ht.1
        (by rw [ha]; exact h0 i)).trans ?_
      rw [ha, hN]
      have h3 : |ω i t - w₁| ≤ M - m := by
        rw [abs_le]
        constructor <;> linarith [hω_mem.1, hω_mem.2, min_le_left w₁ w₂, le_max_left w₁ w₂]
      have h4 : (ω i t - w₁) ^ 2 ≤ (M - m) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h3 2
      refine div_le_div₀ (sq_nonneg _) h4 (by positivity) ?_
      have h5 : m * m ≤ w₁ * ω i t := mul_le_mul (min_le_left _ _) hω_mem.1 hm0.le h₁.le
      nlinarith
    have hE := energy_eq_createdNumber (hpos i t) ((h i).wronskian t)
    have hle : (‖p i t‖ ^ 2 + ω i t ^ 2 * ‖q i t‖ ^ 2) / 2 ≤ M * (N + 1 / 2) := by
      rw [hE]
      exact mul_le_mul hω_mem.2 (by linarith)
        (add_nonneg (createdNumber_nonneg _ _ _) (by norm_num)) hM0.le
    have h6 : 0 ≤ ω i t ^ 2 * ‖q i t‖ ^ 2 := by positivity
    refine ⟨Real.le_sqrt_of_sq_le (by rw [hC]; linarith), (le_div_iff₀ hm0).2 ?_⟩
    refine Real.le_sqrt_of_sq_le ?_
    have h7 : m ^ 2 * ‖q i t‖ ^ 2 ≤ ω i t ^ 2 * ‖q i t‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm0.le hω_mem.1 2) (sq_nonneg _)
    rw [hC]
    nlinarith [sq_nonneg ‖p i t‖]
  have hsmall : Tendsto (fun i => (q i (ε i) - q i 0, p i (ε i) - p i 0)) l (𝓝 0) := by
    have hDε : Tendsto (fun i => D * ε i) l (𝓝 0) := by simpa using hε.const_mul D
    have hdiff : ∀ i, ‖q i (ε i) - q i 0‖ ≤ D * ε i ∧ ‖p i (ε i) - p i 0‖ ≤ D * ε i := by
      intro i
      have hmem : (0 : ℝ) ∈ Icc 0 (ε i) := ⟨le_rfl, hε0 i⟩
      have hmem' : ε i ∈ Icc 0 (ε i) := ⟨hε0 i, le_rfl⟩
      have hcω : Continuous (ω i) :=
        continuous_iff_continuousAt.2 fun t => (hω i t).continuousAt
      have hsqrt : 0 ≤ √C := Real.sqrt_nonneg _
      have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := q i) (f' := p i)
        (C := D) (fun t _ => ((h i).hasDerivAt t).hasDerivWithinAt)
        (fun t ht => (hbound i t ht).1.trans (le_add_of_nonneg_right (by positivity)))
        (convex_Icc 0 (ε i)) hmem hmem'
      have h2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := p i)
        (f' := fun t => (-ω i t ^ 2 : ℝ) • q i t) (C := D)
        (fun t _ => ((h i).toIsSecondOrderSolution.hasDerivAt_deriv
          (hcω.pow 2).neg t).hasDerivWithinAt)
        (fun t ht => by
          have hω_le : ω i t ≤ M := by
            rcases hmono i with hm' | hm'
            · exact ((monotone_of_hasDerivAt_nonneg (hω i) hm') ht.2).trans
                ((hb i).le.trans (le_max_right _ _))
            · exact ((antitone_of_hasDerivAt_nonpos (hω i) hm') ht.1).trans
                ((ha i).le.trans (le_max_left _ _))
          rw [norm_smul, norm_neg, norm_pow, Real.norm_of_nonneg (hpos i t).le]
          exact (mul_le_mul (pow_le_pow_left₀ (hpos i t).le hω_le 2) (hbound i t ht).2
            (norm_nonneg _) (sq_nonneg _)).trans (le_add_of_nonneg_left hsqrt))
        (convex_Icc 0 (ε i)) hmem hmem'
      rw [sub_zero, Real.norm_of_nonneg (hε0 i)] at h1 h2
      exact ⟨h1, h2⟩
    exact (squeeze_zero_norm (fun i => (hdiff i).1) hDε).prodMk_nhds
      (squeeze_zero_norm (fun i => (hdiff i).2) hDε)
  -- the number at the end from the number at the start
  have hval : ∀ i, createdNumber w₂ (q i 0) (p i 0) = (w₂ - w₁) ^ 2 / (4 * w₁ * w₂) := fun i =>
    createdNumber_of_vacuum h₁ h₂ ((h i).wronskian 0) (h0 i)
  have hneg : ∀ i, negativeAmplitude w₂ (q i (ε i)) (p i (ε i))
      = negativeAmplitude w₂ (q i 0) (p i 0)
        + negativeAmplitude w₂ (q i (ε i) - q i 0) (p i (ε i) - p i 0) := fun i => by
    rw [negativeAmplitude, negativeAmplitude, negativeAmplitude, ← add_div]
    ring
  have hzero : Tendsto (fun i => negativeAmplitude w₂ (q i (ε i) - q i 0) (p i (ε i) - p i 0))
      l (𝓝 0) := by
    have hc : Continuous fun z : ℂ × ℂ => negativeAmplitude w₂ z.1 z.2 := by
      unfold negativeAmplitude
      fun_prop
    have := (hc.tendsto 0).comp hsmall
    simpa [negativeAmplitude, Function.comp_def] using this
  have hnorm : ∀ i, ‖negativeAmplitude w₂ (q i 0) (p i 0)‖
      = √((w₂ - w₁) ^ 2 / (4 * w₁ * w₂)) := fun i => by
    rw [← hval i, createdNumber, Real.sqrt_sq (norm_nonneg _)]
  have hlim : Tendsto (fun i => ‖negativeAmplitude w₂ (q i (ε i)) (p i (ε i))‖) l
      (𝓝 √((w₂ - w₁) ^ 2 / (4 * w₁ * w₂))) := by
    have hd : Tendsto (fun i => ‖negativeAmplitude w₂ (q i (ε i)) (p i (ε i))‖
        - √((w₂ - w₁) ^ 2 / (4 * w₁ * w₂))) l (𝓝 0) := by
      refine squeeze_zero_norm (fun i => ?_) (by simpa using hzero.norm)
      rw [← hnorm i, hneg i, Real.norm_eq_abs]
      exact (abs_norm_sub_norm_le _ _).trans_eq (by rw [add_sub_cancel_left])
    have h3 := hd.add_const (√((w₂ - w₁) ^ 2 / (4 * w₁ * w₂)))
    rw [zero_add] at h3
    exact h3.congr fun i => sub_add_cancel _ _
  have h2 := hlim.pow 2
  rwa [Real.sq_sqrt (by positivity)] at h2

end PhysicsMath.QuantumFieldTheory.ParticleCreation
