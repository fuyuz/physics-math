module

public import PhysicsMath.Optics.SmallParticles.Scattering

/-!
# Scattering by a bound charge

A charge on a spring, with the reaction of its own radiation, has in a monochromatic field the
polarizability `α = (q²/m)/(ω₀² - ω² - iω³q²/(6πm))`. The power that it takes from the wave is the
power that it radiates, so `σ = ω Im α` (optical theorem). The formula contains Thomson's cross
section of a free charge for `ω → 0`, Rayleigh's `ω⁴` far below the resonance and, at the
resonance, `σ = 6π/ω₀² = (3/2π) λ₀²`, whatever the charge.

## Physical assumptions
- **The equation of motion** `m(ẍ + ω₀²x) = qE + (q²/6π) x⃛` of a charge in a harmonic force: the
  spring and the radiation reaction of Abraham and Lorentz are inputs that describe the particle.
  The motion is non-relativistic and the particle small compared with the wavelength.
- **Maxwell's equations** for the radiated power (`Scattering.lean`).

Heaviside–Lorentz units with `c = 1`.

## Main definitions
- `IsBoundCharge q m ω₀ E x`, `boundPolarizability q m ω₀ ω`

## Main results
- `isBoundCharge_oscillating_iff`: the monochromatic motion
- `average_work_boundCharge`: the power taken from the wave is `ω Im α |E₀|²/2`
- `work_eq_scatteredPower`, `crossSection_boundPolarizability`: `σ = ω Im α`
- `crossSection_free`, `tendsto_crossSection_free`: Thomson's cross section is the limit `ω → 0`;
  at `ω > 0` the radiation reaction divides it by `1 + (ωq²/6πm)²`
- `tendsto_crossSection_low`, `crossSection_resonance`

## References
- J. D. Jackson, *Classical Electrodynamics*, §16
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §78
-/

@[expose] public section

open MeasureTheory Filter Matrix Complex PhysicsMath.Mathematics
open PhysicsMath.Electromagnetism.Radiation PhysicsMath.Optics.Interfaces
open scoped Topology ComplexConjugate Real

namespace PhysicsMath.Optics.SmallParticles

variable {q m ω₀ ω r : ℝ} {X E₀ : Fin 3 → ℂ}

/-- The equation of motion `m(ẍ + ω₀²x) = qE + (q²/6π) x⃛` of a bound charge with radiation
reaction in the field `E`. -/
structure IsBoundCharge (q m ω₀ : ℝ) (E x : ℝ → Fin 3 → ℝ) : Prop where
  contDiff : ContDiff ℝ 3 x
  motion : ∀ t, m • (deriv (deriv x) t + ω₀ ^ 2 • x t)
    = q • E t + (q ^ 2 / (6 * π)) • deriv (deriv (deriv x)) t

/-- The denominator `ω₀² - ω² - iω³q²/(6πm)` of the polarizability. -/
noncomputable def resonanceDenominator (q m ω₀ ω : ℝ) : ℂ :=
  ((ω₀ ^ 2 - ω ^ 2 : ℝ) : ℂ) - I * ((ω ^ 3 * q ^ 2 / (6 * π * m) : ℝ) : ℂ)

/-- The polarizability `(q²/m)/(ω₀² - ω² - iω³q²/(6πm))` of a bound charge. -/
noncomputable def boundPolarizability (q m ω₀ ω : ℝ) : ℂ :=
  ((q ^ 2 / m : ℝ) : ℂ) / resonanceDenominator q m ω₀ ω

/-- Two complex amplitudes that give the same oscillation are equal. -/
theorem oscillating_injective {a b : Fin 3 → ℂ} (hω : ω ≠ 0)
    (h : ∀ t, oscillating a ω t = oscillating b ω t) : a = b := by
  funext i
  have h0 := congrFun (h 0) i
  have h1 := congrFun (h (π / 2 / ω)) i
  have e : -(I * ω * ((π / 2 / ω : ℝ) : ℂ)) = -(π / 2 * I) := by
    have : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
    push_cast
    field_simp
  have e' : cexp (-(π / 2 * I)) = -I := by rw [exp_neg, exp_pi_div_two_mul_I, inv_I]
  simp only [oscillating, ofReal_zero, mul_zero, neg_zero, exp_zero, mul_one] at h0
  simp only [oscillating, e, e', mul_neg, neg_re, mul_I_re, neg_neg] at h1
  exact Complex.ext h0 h1

/-- **The monochromatic motion**: `x = Re (X e^{-iωt})` solves the equation of motion in the field
`E = Re (E₀ e^{-iωt})` exactly if `m (ω₀² - ω² - iω³q²/(6πm)) X = q E₀`. -/
theorem isBoundCharge_oscillating_iff (hm : m ≠ 0) (hω : ω ≠ 0) :
    IsBoundCharge q m ω₀ (oscillating E₀ ω) (oscillating X ω) ↔
      ∀ i, (m : ℂ) * resonanceDenominator q m ω₀ ω * X i = q * E₀ i := by
  have d1 : deriv (oscillating X ω) = oscillating (fun i => -(I * ω) * X i) ω :=
    deriv_oscillating X ω
  have d2 : deriv (deriv (oscillating X ω))
      = oscillating (fun i => ((-(ω ^ 2) : ℝ) : ℂ) * X i) ω := by
    rw [d1, deriv_oscillating]
    congr 1
    funext i
    push_cast
    linear_combination (ω : ℂ) ^ 2 * X i * I_sq
  have d3 : deriv (deriv (deriv (oscillating X ω)))
      = oscillating (fun i => I * (ω : ℂ) ^ 3 * X i) ω := by
    rw [d2, deriv_oscillating]
    congr 1
    funext i
    push_cast
    ring
  have l : ∀ t, m • (deriv (deriv (oscillating X ω)) t + ω₀ ^ 2 • oscillating X ω t)
      = oscillating (fun i => ((m * (ω₀ ^ 2 - ω ^ 2) : ℝ) : ℂ) * X i) ω t := fun t => by
    rw [d2]
    funext i
    simp only [oscillating, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_assoc, re_ofReal_mul]
    ring
  have r : ∀ t, q • oscillating E₀ ω t
        + (q ^ 2 / (6 * π)) • deriv (deriv (deriv (oscillating X ω))) t
      = oscillating (fun i => (q : ℂ) * E₀ i
        + ((q ^ 2 / (6 * π) : ℝ) : ℂ) * (I * (ω : ℂ) ^ 3 * X i)) ω t := fun t => by
    rw [d3]
    funext i
    simp only [oscillating, Pi.smul_apply, Pi.add_apply, smul_eq_mul, add_mul, add_re,
      mul_assoc ((_ : ℝ) : ℂ), re_ofReal_mul]
  have key : ∀ i, ((m * (ω₀ ^ 2 - ω ^ 2) : ℝ) : ℂ) * X i
        = (q : ℂ) * E₀ i + ((q ^ 2 / (6 * π) : ℝ) : ℂ) * (I * (ω : ℂ) ^ 3 * X i) ↔
      (m : ℂ) * resonanceDenominator q m ω₀ ω * X i = q * E₀ i := by
    intro i
    have e : (m : ℂ) * resonanceDenominator q m ω₀ ω * X i
        = ((m * (ω₀ ^ 2 - ω ^ 2) : ℝ) : ℂ) * X i
          - ((q ^ 2 / (6 * π) : ℝ) : ℂ) * (I * (ω : ℂ) ^ 3 * X i) := by
      have : (m : ℂ) ≠ 0 := ofReal_ne_zero.2 hm
      rw [resonanceDenominator]
      push_cast
      field_simp
    rw [e, sub_eq_iff_eq_add]
  constructor
  · intro h
    have e := oscillating_injective (ω := ω)
      (a := fun i => ((m * (ω₀ ^ 2 - ω ^ 2) : ℝ) : ℂ) * X i)
      (b := fun i => (q : ℂ) * E₀ i + ((q ^ 2 / (6 * π) : ℝ) : ℂ) * (I * (ω : ℂ) ^ 3 * X i)) hω
      fun t => by
        rw [← l, ← r]
        exact h.motion t
    exact fun i => (key i).1 (congrFun e i)
  · intro h
    refine ⟨contDiff_oscillating X ω, fun t => ?_⟩
    rw [l, r]
    congr 2
    funext i
    exact (key i).2 (h i)

/-- The dipole moment `qx` of the monochromatic motion is `α E₀`. -/
theorem dipole_boundCharge (hm : m ≠ 0) (hω : ω ≠ 0) (hD : resonanceDenominator q m ω₀ ω ≠ 0)
    (h : IsBoundCharge q m ω₀ (oscillating E₀ ω) (oscillating X ω)) :
    (q : ℂ) • X = boundPolarizability q m ω₀ ω • E₀ := by
  funext i
  have e := (isBoundCharge_oscillating_iff hm hω).1 h i
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.2 hm
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, boundPolarizability,
    div_mul_eq_mul_div, eq_div_iff hD]
  push_cast
  field_simp
  linear_combination (q : ℂ) * e

/-- **The power taken from the wave**: the mean of `qE · ẋ` over a period, for a motion with the
dipole moment `α E₀`, is `ω Im α |E₀|²/2`. -/
theorem average_work {α : ℂ} (hω : ω ≠ 0) (h : (q : ℂ) • X = α • E₀) :
    (2 * π / ω)⁻¹ * ∫ t in (0 : ℝ)..2 * π / ω,
        (q • oscillating E₀ ω t) ⬝ᵥ deriv (oscillating X ω) t
      = ω * α.im * incidentIntensity E₀ := by
  have hc : ∀ (a : Fin 3 → ℂ) (i : Fin 3), Continuous fun t => oscillating a ω t i := fun a i =>
    (continuous_apply i).comp (contDiff_oscillating a ω (m := 0)).continuous
  have e : ∀ t, (q • oscillating E₀ ω t) ⬝ᵥ deriv (oscillating X ω) t
      = ∑ i, oscillating E₀ ω t i * oscillating (fun i => -(I * ω) * (α * E₀ i)) ω t i := by
    intro t
    rw [deriv_oscillating]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (q : ℂ) * X i = α * E₀ i := congrFun h i
    simp only [oscillating, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm q, mul_assoc, ← re_ofReal_mul q, ← hi]
    ring_nf
  simp only [e]
  rw [intervalIntegral.integral_finsetSum, Finset.mul_sum, incidentIntensity, Finset.sum_div,
    Finset.mul_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    unfold oscillating
    rw [timeAverage_re_mul_re hω]
    simp only [normSq_apply, mul_re, mul_im, map_mul, map_neg, conj_I, conj_ofReal, neg_re,
      neg_im, I_re, I_im, ofReal_re, ofReal_im, conj_re, conj_im]
    ring
  · exact fun i _ => ((hc _ _).mul (hc _ _)).intervalIntegrable _ _

/-- `Im α = ω³|α|²/(6π)`: the loss of the polarizability is the loss by radiation. -/
theorem boundPolarizability_im (hm : m ≠ 0) :
    (boundPolarizability q m ω₀ ω).im
      = ω ^ 3 * normSq (boundPolarizability q m ω₀ ω) / (6 * π) := by
  have h : (resonanceDenominator q m ω₀ ω).im = -(ω ^ 3 * q ^ 2 / (6 * π * m)) := by
    simp [resonanceDenominator, -ofReal_pow, -ofReal_div, -ofReal_mul, -ofReal_sub]
  rw [boundPolarizability, div_im, map_div₀, normSq_ofReal, h]
  simp only [ofReal_im, ofReal_re, zero_mul, zero_div, zero_sub]
  field_simp

/-- **Optical theorem**: `σ = ω Im α`. -/
theorem crossSection_boundPolarizability (hm : m ≠ 0) :
    crossSection (boundPolarizability q m ω₀ ω) ω = ω * (boundPolarizability q m ω₀ ω).im := by
  rw [boundPolarizability_im hm, crossSection]
  ring

/-- **Energy balance**: the mean power that the charge takes from the wave is the mean power that
its dipole radiates. -/
theorem work_eq_scatteredPower (hm : m ≠ 0) (hω : ω ≠ 0) (hr : 0 < r)
    (hD : resonanceDenominator q m ω₀ ω ≠ 0)
    (h : IsBoundCharge q m ω₀ (oscillating E₀ ω) (oscillating X ω)) :
    (2 * π / ω)⁻¹ * ∫ t in (0 : ℝ)..2 * π / ω,
        (q • oscillating E₀ ω t) ⬝ᵥ deriv (oscillating X ω) t
      = meanScatteredPower ((q : ℂ) • X) ω r := by
  have hd := dipole_boundCharge hm hω hD h
  rw [average_work hω hd, hd, average_radiatedPower_oscillating _ hω hr,
    boundPolarizability_im hm, incidentIntensity]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, ← Finset.mul_sum]
  ring

/-- **A free charge**: `σ = (8π/3)(q²/4πm)² / (1 + (ωq²/6πm)²)`. -/
theorem crossSection_free (hm : m ≠ 0) (hω : ω ≠ 0) :
    crossSection (boundPolarizability q m 0 ω) ω
      = 8 * π / 3 * (q ^ 2 / (4 * π * m)) ^ 2 / (1 + (ω * q ^ 2 / (6 * π * m)) ^ 2) := by
  have h : normSq (resonanceDenominator q m 0 ω)
      = ω ^ 4 * (1 + (ω * q ^ 2 / (6 * π * m)) ^ 2) := by
    rw [resonanceDenominator, normSq_apply]
    simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, zero_mul,
      mul_zero, one_mul, sub_zero, zero_add, zero_sub]
    ring
  have h1 : 1 + (ω * q ^ 2 / (6 * π * m)) ^ 2 ≠ 0 := by positivity
  rw [crossSection, boundPolarizability, map_div₀, normSq_ofReal, h]
  field_simp
  ring

/-- **Thomson's cross section** `(8π/3)(q²/4πm)²` of a free charge is the limit of low
frequency. -/
theorem tendsto_crossSection_free (hm : m ≠ 0) :
    Tendsto (fun ω => crossSection (boundPolarizability q m 0 ω) ω) (𝓝[≠] 0)
      (𝓝 (8 * π / 3 * (q ^ 2 / (4 * π * m)) ^ 2)) := by
  have h : ContinuousAt (fun ω => 8 * π / 3 * (q ^ 2 / (4 * π * m)) ^ 2
      / (1 + (ω * q ^ 2 / (6 * π * m)) ^ 2)) 0 :=
    continuousAt_const.div (by fun_prop) (by simp)
  have h' := h.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  simp only [zero_mul, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, div_one] at h'
  refine h'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ω hω
  exact (crossSection_free hm hω).symm

/-- **Far below the resonance** `σ` grows as `ω⁴`. -/
theorem tendsto_crossSection_low (hω₀ : ω₀ ≠ 0) :
    Tendsto (fun ω => crossSection (boundPolarizability q m ω₀ ω) ω / ω ^ 4) (𝓝[≠] 0)
      (𝓝 ((q ^ 2 / (m * ω₀ ^ 2)) ^ 2 / (6 * π))) := by
  have h : ContinuousAt (fun ω => normSq (boundPolarizability q m ω₀ ω) / (6 * π)) 0 := by
    refine (continuous_normSq.continuousAt.comp ?_).div_const _
    refine continuousAt_const.div ?_ ?_
    · unfold resonanceDenominator
      fun_prop
    · simp [resonanceDenominator, hω₀]
  have e : normSq (boundPolarizability q m ω₀ 0) / (6 * π)
      = (q ^ 2 / (m * ω₀ ^ 2)) ^ 2 / (6 * π) := by
    have : resonanceDenominator q m ω₀ 0 = ((ω₀ ^ 2 : ℝ) : ℂ) := by
      simp [resonanceDenominator]
    rw [boundPolarizability, this, ← ofReal_div, normSq_ofReal, div_div, sq (_ / _)]
  have h' := h.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  rw [e] at h'
  refine h'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ω (hω : ω ≠ 0)
  rw [crossSection]
  field_simp

/-- **At the resonance** `σ = 6π/ω₀² = (3/2π) λ₀²` with `λ₀ = 2π/ω₀`, whatever the charge and the
mass. -/
theorem crossSection_resonance (hq : q ≠ 0) (hm : m ≠ 0) (hω₀ : ω₀ ≠ 0) :
    crossSection (boundPolarizability q m ω₀ ω₀) ω₀ = 6 * π / ω₀ ^ 2 ∧
      6 * π / ω₀ ^ 2 = 3 / (2 * π) * (2 * π / ω₀) ^ 2 := by
  have h : normSq (resonanceDenominator q m ω₀ ω₀) = (ω₀ ^ 3 * q ^ 2 / (6 * π * m)) ^ 2 := by
    rw [resonanceDenominator, sub_self, ofReal_zero, zero_sub, normSq_neg, map_mul, normSq_I,
      one_mul, normSq_ofReal, ← sq]
  refine ⟨?_, by field_simp; ring⟩
  rw [crossSection, boundPolarizability, map_div₀, normSq_ofReal, h]
  field_simp

end PhysicsMath.Optics.SmallParticles
