module

public import PhysicsMath.QuantumFieldTheory.ParticleCreation.Modes

/-!
# A sudden change of the frequency

A mode that is in the vacuum while its frequency is `ω₁` contains, after a sudden change to `ω₂`,
`N = (ω₁ - ω₂)² / (4 ω₁ ω₂)` quanta.

## Physical assumptions
Those of `Modes.lean`: the quantized mode is a harmonic oscillator in the vacuum of the early
times; the external field `ω(t)` is given and not changed by the particles (an input).

## Main definitions
- `suddenFrequency ω₁ ω₂`, `suddenMode ω₁ ω₂`, `suddenModeDeriv ω₁ ω₂`

## Main results
- `createdNumber_of_vacuum`
- `isModeSolution_suddenMode`, `createdNumber_sudden`

## Not covered
Changes of the frequency that take a finite time are in `FrequencyChange.lean`.

## References
- L. Parker, *Quantized Fields and Particle Creation in Expanding Universes. I*, Phys. Rev. 183,
  1057 (1969)
-/

@[expose] public section

open Complex Set PhysicsMath.Mathematics
open scoped ComplexConjugate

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

end PhysicsMath.QuantumFieldTheory.ParticleCreation
