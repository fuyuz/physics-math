module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.Optics.Interfaces.Fresnel

/-!
# Energy flux at the interface: reflectance and transmittance

The energy flux of the real fields `Re E`, `Re H` is the Poynting vector `E × H` (Heaviside–
Lorentz units, `c = 1`). Its normal component averaged over a period is `½ Re(E × H*)_z`. That the
Poynting vector is the energy flux is used here as the definition of the flux; the energy balance
of fields in matter is not derived in this theory.

## Physical assumptions
- `SolvesInterface`, `Postulates.lean`, through Fresnel's formulas.

## Main results
- `timeAverage_re_mul_re`: `⟨Re(a e^{-iωt}) Re(b e^{-iωt})⟩ = Re(a b*)/2`
- `flux_total`: the incident and reflected waves do not interfere in the normal flux
- `flux_conservation`: incident plus reflected flux is the transmitted flux
- `reflectance_add_transmittance_s`, `..._p`: `R + T = 1`

## References
- J. D. Jackson, *Classical Electrodynamics*, §7.3
- M. Born, E. Wolf, *Principles of Optics*, §1.5.3
-/

@[expose] public section

open Complex PhysicsMath.Mathematics
open scoped ComplexConjugate Real

namespace PhysicsMath.Optics.Interfaces

/-- The average over a period of the product of two real oscillating quantities with complex
amplitudes `a` and `b`. -/
theorem timeAverage_re_mul_re {ω : ℝ} (hω : ω ≠ 0) (a b : ℂ) :
    (2 * π / ω)⁻¹ * ∫ t in (0 : ℝ)..2 * π / ω,
        (a * exp (-(I * ω * t))).re * (b * exp (-(I * ω * t))).re
      = (a * conj b).re / 2 := by
  set c : ℂ := -(2 * I * ω) with hc
  have hc0 : c ≠ 0 := by
    rw [hc, neg_ne_zero]
    exact mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (ofReal_ne_zero.2 hω)
  have h : ∀ t : ℝ, (a * exp (-(I * ω * t))).re * (b * exp (-(I * ω * t))).re
      = (a * conj b).re / 2 + (a * b * exp (c * t)).re / 2 := by
    intro t
    set z := exp (-(I * ω * t)) with hz
    have h1 : exp (c * t) = z * z := by
      rw [hz, ← exp_add, hc]
      ring_nf
    have h2 : normSq z = 1 := by
      rw [normSq_eq_norm_sq, hz, norm_exp]
      simp
    have h3 : (a * conj b).re = (a * z * conj (b * z)).re := by
      have : a * z * conj (b * z) = a * conj b * (z * conj z) := by
        rw [map_mul]
        ring
      rw [this, mul_conj, h2, ofReal_one, mul_one]
    have h4 : a * b * (z * z) = a * z * (b * z) := by ring
    rw [h3, h1, h4]
    simp only [mul_re (a * z), conj_re, conj_im]
    ring
  have hint : ∫ t in (0 : ℝ)..2 * π / ω, (a * b * exp (c * t)).re = 0 := by
    have hi : IntervalIntegrable (fun t : ℝ => a * b * exp (c * t)) MeasureTheory.volume 0
        (2 * π / ω) := (by fun_prop : Continuous fun t : ℝ => a * b * exp (c * t))
          |>.intervalIntegrable _ _
    have h1 := reCLM.intervalIntegral_comp_comm hi
    simp only [reCLM_apply] at h1
    rw [h1, intervalIntegral.integral_const_mul, integral_exp_mul_complex hc0]
    have h2 : c * ((2 * π / ω : ℝ) : ℂ) = (-2 : ℤ) * (2 * π * I) := by
      have : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
      rw [hc]
      push_cast
      field_simp
    rw [h2, exp_int_mul_two_pi_mul_I]
    simp
  simp only [h]
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((by fun_prop : Continuous fun t : ℝ => (a * b * exp (c * t)).re / 2).intervalIntegrable _ _),
    intervalIntegral.integral_div, intervalIntegral.integral_div, hint,
    intervalIntegral.integral_const]
  have := Real.pi_pos.ne'
  rw [zero_div, add_zero, sub_zero, smul_eq_mul]
  field_simp

/-- The time-averaged flux `½ Re(E × H*)_z` through the interface, `H = B/μ`, of the amplitudes
`e`, `b`. -/
noncomputable def normalFlux (μ : ℝ) (e b : Fin 3 → ℂ) : ℝ :=
  (e 0 * conj (b 1 / μ) - e 1 * conj (b 0 / μ)).re / 2

theorem normalFlux_polarizedWave (M : Medium) (k₀ k₂ : ℂ) (ω : ℝ) (A B : ℂ) :
    normalFlux M.μ (polarizedWave M k₀ k₂ ω A B).e (polarizedWave M k₀ k₂ ω A B).b
      = (k₂.re / M.ε * normSq B + k₂.re / M.μ * normSq A) / (2 * ω) := by
  have hμ : (M.μ : ℂ) ≠ 0 := ofReal_ne_zero.2 M.μ_pos.ne'
  have h : (polarizedWave M k₀ k₂ ω A B).e 0 * conj ((polarizedWave M k₀ k₂ ω A B).b 1 / M.μ)
      - (polarizedWave M k₀ k₂ ω A B).e 1 * conj ((polarizedWave M k₀ k₂ ω A B).b 0 / M.μ)
      = k₂ * ((normSq B / (ω * M.ε) : ℝ) : ℂ) + conj k₂ * ((normSq A / (ω * M.μ) : ℝ) : ℂ) := by
    simp only [polarizedWave, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_div_cancel_left₀ _ hμ]
    simp only [map_div₀, map_neg, map_mul, conj_ofReal, ofReal_div, ofReal_mul,
      normSq_eq_conj_mul_self]
    ring
  rw [normalFlux, h, add_re, re_mul_ofReal, re_mul_ofReal, conj_re]
  ring

/-- `1 - |r|² = (Re b / a) |t|²` for real `a > 0`. -/
theorem one_sub_normSq_reflectionRatio {a : ℝ} (ha : 0 < a) {b : ℂ} (hab : (a : ℂ) + b ≠ 0) :
    1 - normSq (reflectionRatio a b) = b.re / a * normSq (transmissionRatio a b) := by
  have hn : normSq (a + b) ≠ 0 := by rwa [Ne, normSq_eq_zero]
  have h2 : normSq ((a : ℂ) + b) - normSq ((a : ℂ) - b) = 4 * a * b.re := by
    simp only [normSq_apply, add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im]
    ring
  have h3 : normSq (2 * (a : ℂ)) = 4 * a ^ 2 := by
    rw [normSq_mul, normSq_ofReal]
    norm_num
    ring
  rw [reflectionRatio, transmissionRatio, normSq_div, normSq_div, h3, one_sub_div hn, h2]
  have := ha.ne'
  field_simp

namespace Incidence

variable {M₁ M₂ : Medium} (g : Incidence M₁ M₂)

/-- The reflectance `R_s = |r_s|²`. -/
noncomputable def reflectanceS : ℝ := normSq g.rs

/-- The transmittance `T_s`, the ratio of transmitted to incident normal flux. -/
noncomputable def transmittanceS : ℝ :=
  (g.p₂.re / M₂.μ) / (g.p₁ / M₁.μ) * normSq g.ts

/-- The reflectance `R_p = |r_p|²`. -/
noncomputable def reflectanceP : ℝ := normSq g.rp

/-- The transmittance `T_p`, the ratio of transmitted to incident normal flux. -/
noncomputable def transmittanceP : ℝ :=
  (g.p₂.re / M₂.ε) / (g.p₁ / M₁.ε) * normSq g.tp

/-- **Conservation of energy** `R + T = 1` for the `s` polarization. -/
theorem reflectance_add_transmittance_s : g.reflectanceS + g.transmittanceS = 1 := by
  have h := one_sub_normSq_reflectionRatio (div_pos g.p₁_pos M₁.μ_pos) (b := g.p₂ / M₂.μ)
    (by rw [ofReal_div]; exact g.s_ne_zero)
  rw [ofReal_div, div_ofReal_re] at h
  simp only [reflectanceS, transmittanceS, rs, ts]
  linarith

/-- **Conservation of energy** `R + T = 1` for the `p` polarization. -/
theorem reflectance_add_transmittance_p : g.reflectanceP + g.transmittanceP = 1 := by
  have h := one_sub_normSq_reflectionRatio (div_pos g.p₁_pos M₁.ε_pos) (b := g.p₂ / M₂.ε)
    (by rw [ofReal_div]; exact g.p_ne_zero)
  rw [ofReal_div, div_ofReal_re] at h
  simp only [reflectanceP, transmittanceP, rp, tp]
  linarith

/-- The reflected flux is `-R` and the transmitted flux `T` times the incident flux, separately
for each polarization. -/
theorem flux_reflected_transmitted (A B : ℂ) :
    normalFlux M₁.μ (g.reflected A B).e (g.reflected A B).b
        = -((g.p₁ / M₁.ε * (g.reflectanceP * normSq B)
          + g.p₁ / M₁.μ * (g.reflectanceS * normSq A)) / (2 * g.ω)) ∧
      normalFlux M₂.μ (g.transmitted A B).e (g.transmitted A B).b
        = (g.p₁ / M₁.ε * (g.transmittanceP * normSq B)
          + g.p₁ / M₁.μ * (g.transmittanceS * normSq A)) / (2 * g.ω) := by
  have hp := g.p₁_pos.ne'
  have h₁ := M₁.ε_pos.ne'
  have h₂ := M₁.μ_pos.ne'
  constructor
  · rw [reflected, normalFlux_polarizedWave, neg_re, ofReal_re, normSq_mul, normSq_mul,
      reflectanceP, reflectanceS]
    ring
  · rw [transmitted, normalFlux_polarizedWave, normSq_mul, normSq_mul, transmittanceP,
      transmittanceS]
    field_simp

/-- **Conservation of energy**: the incident flux plus the (negative) reflected flux equals the
transmitted flux. -/
theorem flux_conservation (A B : ℂ) :
    normalFlux M₁.μ (g.incident A B).e (g.incident A B).b
        + normalFlux M₁.μ (g.reflected A B).e (g.reflected A B).b
      = normalFlux M₂.μ (g.transmitted A B).e (g.transmitted A B).b := by
  have hs := g.reflectance_add_transmittance_s
  have hp := g.reflectance_add_transmittance_p
  rw [(g.flux_reflected_transmitted A B).1, (g.flux_reflected_transmitted A B).2, incident,
    normalFlux_polarizedWave, ofReal_re]
  linear_combination (-(g.p₁ / M₁.ε * normSq B / (2 * g.ω))) * hp
    - (g.p₁ / M₁.μ * normSq A / (2 * g.ω)) * hs

/-- The flux of the total field in the first medium at the interface is the sum of the incident and
reflected fluxes: the interference terms have no normal flux. -/
theorem flux_total (A B : ℂ) :
    normalFlux M₁.μ ((g.incident A B).e + (g.reflected A B).e)
        ((g.incident A B).b + (g.reflected A B).b)
      = normalFlux M₁.μ (g.incident A B).e (g.incident A B).b
        + normalFlux M₁.μ (g.reflected A B).e (g.reflected A B).b := by
  rw [g.flux_conservation]
  have h : tangentialAmplitude M₁.μ (g.incident A B)
      + tangentialAmplitude M₁.μ (g.reflected A B)
      = tangentialAmplitude M₂.μ (g.transmitted A B) :=
    (g.matching_iff A B _ _ _ _).2
      ⟨(ratio_iff g.s_ne_zero).2 ⟨rfl, rfl⟩, (ratio_iff g.p_ne_zero).2 ⟨rfl, rfl⟩⟩
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  change (g.incident A B).e 0 + (g.reflected A B).e 0 = (g.transmitted A B).e 0 at h0
  change (g.incident A B).e 1 + (g.reflected A B).e 1 = (g.transmitted A B).e 1 at h1
  change (g.incident A B).b 0 / M₁.μ + (g.reflected A B).b 0 / M₁.μ
    = (g.transmitted A B).b 0 / M₂.μ at h2
  change (g.incident A B).b 1 / M₁.μ + (g.reflected A B).b 1 / M₁.μ
    = (g.transmitted A B).b 1 / M₂.μ at h3
  simp only [normalFlux, Pi.add_apply, add_div, h0, h1, h2, h3]

end Incidence

end PhysicsMath.Optics.Interfaces
