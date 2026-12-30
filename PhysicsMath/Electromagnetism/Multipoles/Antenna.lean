module

public import PhysicsMath.Electromagnetism.Multipoles.LongWave
public import PhysicsMath.Mathematics.CosineIntegralBound
public import PhysicsMath.Mathematics.SphereZonal

/-!
# The half-wave antenna

A thin straight antenna of length `π/ω`, half a wavelength, on the third axis carries the current
`I₀ cos ωz`. Its far field is that of the transform `ĵ(κ) = ∫ I₀ cos(ωz) e^{-iκ_z z} dz ẑ`, and
the mean power is `(1/2) I₀² R` with the radiation resistance
`R = (1/2π) ∫₀^π cos²((π/2) cos θ)/sin θ dθ`, about `73 Ω`. Two equal antennas at a distance `d`
radiate with the additional factor `4 cos²(ωn·d/2)`.

## Physical assumptions
The current in the antenna is given (it is not solved for as a boundary value problem). The
antenna is a line current, so that its transform is defined directly; the formula
`(ω²/32π²)|n × ĵ(ωn)|²` for the power per solid angle is proved in `Sources.lean` for twice
continuously differentiable currents.

## Main definitions
- `halfWaveTransform`, `halfWaveResistance`

## Main results
- `power_halfWave_angle`: the pattern `I₀² cos²((π/2) cos θ)/(8π² sin²θ)`
- `power_halfWave`: `P = (1/2) I₀² R`
- `halfWaveResistance_eq`, `integral_halfWave_bounds`, `halfWaveResistance_ohm`
- `sourceTransform_translate`, `interference`

## References
- J. D. Jackson, *Classical Electrodynamics*, §9.4
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §67
-/

@[expose] public section

open MeasureTheory Matrix Complex PhysicsMath.Mathematics
open PhysicsMath.Electromagnetism.Electrostatics
open scoped Real

namespace PhysicsMath.Electromagnetism.Multipoles

variable {I₀ ω : ℝ}

/-- The transform of the current `I₀ cos ωz`, `|z| ≤ π/(2ω)`, on the third axis. -/
noncomputable def halfWaveTransform (I₀ ω : ℝ) (κ : Space) : Fin 3 → ℂ :=
  ![0, 0, ∫ z in -(π / (2 * ω))..π / (2 * ω),
    (I₀ * Real.cos (ω * z) : ℂ) * cexp (-(I * (κ 2 * z : ℝ)))]

/-- The integral of the half-wave current with the phase of the direction `cos θ = c`. -/
theorem integral_halfWave_phase (hω : ω ≠ 0) {c : ℝ} (hc : 1 - c ^ 2 ≠ 0) :
    ∫ z in -(π / (2 * ω))..π / (2 * ω),
      (Real.cos (ω * z) : ℂ) * cexp (-(I * (ω * c * z : ℝ)))
      = (2 * Real.cos (π / 2 * c) / (ω * (1 - c ^ 2)) : ℝ) := by
  set F : ℝ → ℂ := fun z => cexp (-(I * (ω * c * z : ℝ)))
    * ((Real.sin (ω * z) : ℂ) - I * c * Real.cos (ω * z)) / (ω * (1 - c ^ 2) : ℝ) with hF
  have hd : ∀ z : ℝ, HasDerivAt F
      ((Real.cos (ω * z) : ℂ) * cexp (-(I * (ω * c * z : ℝ)))) z := fun z => by
    have h0 : HasDerivAt (fun z : ℝ => ω * z) ω z := by
      simpa using (hasDerivAt_id z).const_mul ω
    have h1 : HasDerivAt (fun z : ℝ => cexp (-(I * (ω * c * z : ℝ))))
        (cexp (-(I * (ω * c * z : ℝ))) * -(I * (ω * c : ℝ))) z := by
      have h := ((hasDerivAt_id z).const_mul (ω * c)).ofReal_comp.const_mul I
      simp only [id, mul_one] at h
      exact h.neg.cexp
    have h2 := h0.sin.ofReal_comp
    have h3 := h0.cos.ofReal_comp.const_mul (I * c)
    refine ((h1.mul (h2.sub h3)).div_const _).congr_deriv ?_
    have hw : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
    have hc' : (1 : ℂ) - c ^ 2 ≠ 0 := by exact_mod_cast hc
    simp only [Pi.sub_apply]
    push_cast
    field_simp
    linear_combination ((c : ℂ) ^ 2 * Complex.cos (ω * z)) * I_sq
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have h1 : ω * (π / (2 * ω)) = π / 2 := by field_simp
  have h2 : ω * c * (π / (2 * ω)) = π / 2 * c := by field_simp
  simp only [hF, mul_neg, h1, h2, Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two,
    Real.cos_pi_div_two]
  have h3 := Complex.two_cos ((π / 2 * c : ℝ) : ℂ)
  rw [ofReal_div, ofReal_mul 2, ofReal_cos, ofReal_ofNat, h3]
  push_cast
  ring_nf

/-- **The pattern** of the half-wave antenna. -/
theorem power_halfWave_angle (hω : ω ≠ 0) {n : Space} (hn : n ⬝ᵥ n = 1) :
    ω ^ 2 / (32 * π ^ 2)
        * ∑ i, normSq (((fun k => (n k : ℂ)) ⨯₃ halfWaveTransform I₀ ω (ω • n)) i)
      = I₀ ^ 2 / (8 * π ^ 2) * (Real.cos (π / 2 * n 2) ^ 2 / (1 - n 2 ^ 2)) := by
  have hs : n 0 ^ 2 + n 1 ^ 2 = 1 - n 2 ^ 2 := by
    rw [dotProduct, Fin.sum_univ_three] at hn
    linear_combination hn
  have h : ∑ i, normSq (((fun k => (n k : ℂ)) ⨯₃ halfWaveTransform I₀ ω (ω • n)) i)
      = (1 - n 2 ^ 2) * normSq (halfWaveTransform I₀ ω (ω • n) 2) := by
    have h0 : halfWaveTransform I₀ ω (ω • n) 0 = 0 := rfl
    have h1 : halfWaveTransform I₀ ω (ω • n) 1 = 0 := rfl
    simp only [Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, h0, h1, mul_zero, sub_zero, zero_sub, normSq_neg, map_mul, normSq_ofReal,
      sub_self, map_zero, add_zero, ← hs]
    ring
  rw [h]
  rcases eq_or_ne (1 - n 2 ^ 2) 0 with hc | hc
  · rw [hc, zero_mul, mul_zero, div_zero, mul_zero]
  have e : halfWaveTransform I₀ ω (ω • n) 2
      = (I₀ * (2 * Real.cos (π / 2 * n 2) / (ω * (1 - n 2 ^ 2))) : ℝ) := by
    change ∫ z in -(π / (2 * ω))..π / (2 * ω),
      (I₀ * Real.cos (ω * z) : ℂ) * cexp (-(I * (ω * n 2 * z : ℝ))) = _
    simp only [mul_assoc (I₀ : ℂ)]
    rw [intervalIntegral.integral_const_mul, integral_halfWave_phase hω hc, ← ofReal_mul]
  rw [e, normSq_ofReal]
  field_simp
  ring

private theorem halfWave_pattern_eq (c : ℝ) :
    Real.cos (π / 2 * c) ^ 2 / (1 - c ^ 2)
      = π / 4 * ((1 - Real.cos (π * (1 + c))) / (π * (1 + c))
        + (1 - Real.cos (π * (1 - c))) / (π * (1 - c))) := by
  have hcos : ∀ s : ℝ, s ^ 2 = 1 → 1 - Real.cos (π * (1 + s * c))
      = 2 * Real.cos (π / 2 * c) ^ 2 := fun s hs => by
    have h : Real.cos (π * (s * c)) = Real.cos (π * c) := by
      rcases sq_eq_one_iff.1 hs with rfl | rfl <;> simp
    have h2 := Real.cos_two_mul (π / 2 * c)
    rw [show 2 * (π / 2 * c) = π * c by ring] at h2
    rw [mul_add, mul_one, add_comm, Real.cos_add_pi, h, h2]
    ring
  have h1 := hcos 1 (one_pow 2)
  have h2 := hcos (-1) neg_one_sq
  rw [one_mul] at h1
  rw [neg_one_mul, ← sub_eq_add_neg] at h2
  rw [h1, h2]
  have hπ := Real.pi_ne_zero
  rcases eq_or_ne (1 + c) 0 with ha | ha
  · obtain rfl : c = -1 := by linear_combination ha
    simp [Real.cos_neg]
  rcases eq_or_ne (1 - c) 0 with hb | hb
  · obtain rfl : c = 1 := by linear_combination -hb
    simp
  have h : 1 - c ^ 2 = (1 - c) * (1 + c) := by ring
  rw [h]
  field_simp
  ring

private theorem continuous_halfWave_pattern :
    Continuous fun c : ℝ => Real.cos (π / 2 * c) ^ 2 / (1 - c ^ 2) := by
  simp only [halfWave_pattern_eq]
  exact continuous_const.mul ((continuous_one_sub_cos_div.comp (by fun_prop)).add
    (continuous_one_sub_cos_div.comp (by fun_prop)))

/-- `∫_{-1}^{1} cos²(πc/2)/(1 - c²) dc = (1/2) ∫₀^{2π} (1 - cos u)/u du`. -/
private theorem integral_halfWave_pattern :
    ∫ c in (-1 : ℝ)..1, Real.cos (π / 2 * c) ^ 2 / (1 - c ^ 2)
      = (∫ u in (0 : ℝ)..2 * π, (1 - Real.cos u) / u) / 2 := by
  have hg := continuous_one_sub_cos_div
  have h1 : ∫ c in (-1 : ℝ)..1, (1 - Real.cos (π * (1 + c))) / (π * (1 + c))
      = π⁻¹ * ∫ u in (0 : ℝ)..2 * π, (1 - Real.cos u) / u := by
    have h := intervalIntegral.integral_comp_mul_add (a := -1) (b := 1)
      (fun u => (1 - Real.cos u) / u) Real.pi_ne_zero π
    simp only [mul_add, mul_one, add_comm π, smul_eq_mul] at h ⊢
    rw [h]
    ring_nf
  have h2 : ∫ c in (-1 : ℝ)..1, (1 - Real.cos (π * (1 - c))) / (π * (1 - c))
      = π⁻¹ * ∫ u in (0 : ℝ)..2 * π, (1 - Real.cos u) / u := by
    have h := intervalIntegral.integral_comp_neg (a := -1) (b := 1)
      (fun c => (1 - Real.cos (π * (1 + c))) / (π * (1 + c)))
    simp only [neg_neg, ← sub_eq_add_neg] at h
    rw [h, h1]
  simp only [halfWave_pattern_eq]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add, h1, h2]
  · have := Real.pi_ne_zero
    field_simp
    ring
  all_goals exact (hg.comp (by fun_prop)).intervalIntegrable _ _

/-- The radiation resistance `(1/2π) ∫₀^π cos²((π/2) cos θ)/sin θ dθ` of the half-wave antenna,
in units of the impedance of the vacuum. -/
noncomputable def halfWaveResistance : ℝ :=
  (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..π, Real.cos (π / 2 * Real.cos θ) ^ 2 / Real.sin θ

private theorem integral_angle :
    ∫ θ in (0 : ℝ)..π, Real.cos (π / 2 * Real.cos θ) ^ 2 / Real.sin θ
      = ∫ c in (-1 : ℝ)..1, Real.cos (π / 2 * c) ^ 2 / (1 - c ^ 2) := by
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π) (f := Real.cos)
    (f' := fun θ => -Real.sin θ) (g := fun c => Real.cos (π / 2 * c) ^ 2 / (1 - c ^ 2))
    (fun θ _ => Real.hasDerivAt_cos θ) (by fun_prop) continuous_halfWave_pattern
  rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1 : ℝ) 1] at h
  rw [← neg_inj, ← h, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [Function.comp_apply, mul_neg, neg_inj, ← Real.sin_sq]
  rcases eq_or_ne (Real.sin θ) 0 with h0 | h0
  · simp [h0]
  field_simp

/-- `R = (1/4π) ∫₀^{2π} (1 - cos u)/u du`. -/
theorem halfWaveResistance_eq :
    halfWaveResistance = (4 * π)⁻¹ * ∫ u in (0 : ℝ)..2 * π, (1 - Real.cos u) / u := by
  rw [halfWaveResistance, integral_angle, integral_halfWave_pattern]
  ring

/-- **The power of the half-wave antenna** is `(1/2) I₀² R`. -/
theorem power_halfWave (hω : ω ≠ 0) :
    totalMeanPower ω (fun n => halfWaveTransform I₀ ω (ω • n))
      = I₀ ^ 2 * halfWaveResistance / 2 := by
  have e : ∀ᵐ n ∂sphereMeasure 3, ω ^ 2 / (32 * π ^ 2)
        * ∑ i, normSq (((fun k => (n k : ℂ)) ⨯₃ halfWaveTransform I₀ ω (ω • n)) i)
      = I₀ ^ 2 / (8 * π ^ 2)
        * (Real.cos (π / 2 * (n ⬝ᵥ Pi.single 2 1)) ^ 2 / (1 - (n ⬝ᵥ Pi.single 2 1) ^ 2)) := by
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
    rw [power_halfWave_angle hω hn, dotProduct_single, mul_one]
  rw [totalMeanPower, integral_congr_ae e, integral_const_mul,
    integral_sphere_zonal (by rw [single_dotProduct, Pi.single_eq_same, mul_one])
      continuous_halfWave_pattern, halfWaveResistance, integral_angle]
  field_simp
  ring

/-- `1.21 < ∫₀^π cos²((π/2) cos θ)/sin θ dθ < 1.23`. -/
theorem integral_halfWave_bounds :
    1.21 < ∫ θ in (0 : ℝ)..π, Real.cos (π / 2 * Real.cos θ) ^ 2 / Real.sin θ ∧
      ∫ θ in (0 : ℝ)..π, Real.cos (π / 2 * Real.cos θ) ^ 2 / Real.sin θ < 1.23 := by
  rw [integral_angle, integral_halfWave_pattern]
  have h := integral_one_sub_cos_div_bounds
  constructor
  · linarith [h.1]
  · linarith [h.2]

/-- With the impedance `376.73 Ω` of the vacuum the resistance is about `73 Ω`. -/
theorem halfWaveResistance_ohm :
    72 < 376.73 * halfWaveResistance ∧ 376.73 * halfWaveResistance < 74 := by
  have h := integral_halfWave_bounds
  have l1 := Real.pi_gt_d2
  have l2 := Real.pi_lt_d2
  rw [halfWaveResistance, inv_mul_eq_div, mul_div_assoc', lt_div_iff₀ Real.two_pi_pos,
    div_lt_iff₀ Real.two_pi_pos]
  constructor
  · linarith [h.1]
  · linarith [h.2]

/-! ### Two antennas -/

/-- The transform of a shifted current: `e^{-iκ·d} ĵ(κ)`. -/
theorem sourceTransform_translate (g : Space → ℂ) (d κ : Space) :
    sourceTransform (fun y => g (y - d)) κ
      = cexp (-(I * (κ ⬝ᵥ d : ℝ))) * sourceTransform g κ := by
  rw [sourceTransform, sourceTransform, ← integral_const_mul,
    ← integral_add_right_eq_self (μ := volume) _ d]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [add_sub_cancel_right, dotProduct_add, ofReal_add, mul_add, neg_add, Complex.exp_add]
  ring

/-- **Interference**: two equal currents at a distance `d`, with the transforms `J` and
`e^{-iωn·d} J`, radiate into the direction `n` with the factor `4 cos²(ωn·d/2)`. -/
theorem interference (ω : ℝ) (d n : Space) (J : Fin 3 → ℂ) :
    ∑ i, normSq (((fun k => (n k : ℂ))
        ⨯₃ (J + cexp (-(I * ((ω • n) ⬝ᵥ d : ℝ))) • J)) i)
      = 4 * Real.cos (ω * (n ⬝ᵥ d) / 2) ^ 2
        * ∑ i, normSq (((fun k => (n k : ℂ)) ⨯₃ J) i) := by
  have h : ∀ θ : ℝ, normSq (1 + cexp (-(I * θ))) = 4 * Real.cos (θ / 2) ^ 2 := fun θ => by
    have e : -(I * θ) = ((-θ : ℝ) : ℂ) * I := by
      push_cast
      ring
    have h2 := Real.cos_two_mul (θ / 2)
    rw [mul_div_cancel₀ θ two_ne_zero] at h2
    rw [e, exp_mul_I, ← ofReal_cos, ← ofReal_sin, normSq_apply]
    simp only [add_re, add_im, one_re, one_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
      Real.cos_neg, Real.sin_neg]
    linear_combination Real.sin_sq_add_cos_sq θ + 2 * h2
  rw [smul_dotProduct, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← h, ← map_mul normSq]
  congr 1
  rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end PhysicsMath.Electromagnetism.Multipoles
