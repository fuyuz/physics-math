module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.Electromagnetism.GuidedWaves.MeanValues
public import PhysicsMath.Electromagnetism.GuidedWaves.Tube

/-!
# The cutoff frequency of a waveguide

A mode of a tube with the transverse wave number `γ > 0` has `ω² = k² + γ²`. It propagates, with a
real wave number `k ≠ 0`, exactly for `ω > γ`; the phase velocity `ω/k` times the group velocity
`dω/dk = k/ω` is `1`. For `ω < γ` the wave number is `k = i√(γ² - ω²)`, the field decays like
`e^{-√(γ² - ω²) z}`, and a mode with only `E_z` or only `B_z` carries no energy along the tube on
the average.

## Physical assumptions
Those of `Tube.lean`.

## Main results
- `exists_wavenumber_iff`: the modes that propagate
- `hasDerivAt_frequency`, `phaseVelocity_mul_groupVelocity`
- `gammaSq_below_cutoff`, `norm_guideWave_below_cutoff`
- `meanFlux_modeE_below_cutoff`, `meanFlux_modeB_below_cutoff`

Not covered: the energy flux below cutoff for a mode with both `E_z` and `B_z`, which vanishes only
after the integration over the cross section.

## References
- J. D. Jackson, *Classical Electrodynamics*, §8.3
-/

@[expose] public section

open Complex PhysicsMath.SpaceTime.Minkowski PhysicsMath.Optics.Interfaces
open scoped ComplexConjugate Matrix

namespace PhysicsMath.Electromagnetism.GuidedWaves

/-- **The cutoff**: there is a wave with a real wave number `k ≠ 0` exactly for `ω > γ`. -/
theorem exists_wavenumber_iff {ω γ : ℝ} (hω : 0 < ω) (hγ : 0 ≤ γ) :
    (∃ k : ℝ, k ≠ 0 ∧ ω ^ 2 = k ^ 2 + γ ^ 2) ↔ γ < ω := by
  constructor
  · rintro ⟨k, hk, h⟩
    have : 0 < k ^ 2 := by positivity
    exact (pow_lt_pow_iff_left₀ hγ hω.le two_ne_zero).1 (by linarith)
  · intro h
    have h' : 0 < ω ^ 2 - γ ^ 2 :=
      sub_pos.2 (pow_lt_pow_left₀ h hγ two_ne_zero)
    refine ⟨√(ω ^ 2 - γ ^ 2), (Real.sqrt_pos.2 h').ne', ?_⟩
    rw [Real.sq_sqrt h'.le]
    ring

/-- **The group velocity** of the dispersion relation `ω = √(k² + γ²)` is `k/ω`. -/
theorem hasDerivAt_frequency {γ : ℝ} (hγ : γ ≠ 0) (k : ℝ) :
    HasDerivAt (fun k => √(k ^ 2 + γ ^ 2)) (k / √(k ^ 2 + γ ^ 2)) k := by
  have h : 0 < k ^ 2 + γ ^ 2 := by positivity
  have hd := ((hasDerivAt_pow 2 k).add_const (γ ^ 2)).sqrt h.ne'
  refine hd.congr_deriv ?_
  have := (Real.sqrt_pos.2 h).ne'
  field_simp
  ring

/-- **Phase velocity times group velocity** is `1`, the square of the speed of light. -/
theorem phaseVelocity_mul_groupVelocity {ω k : ℝ} (hω : ω ≠ 0) (hk : k ≠ 0) :
    ω / k * (k / ω) = 1 := by
  field_simp

/-- Below cutoff the wave number `k = i√(γ² - ω²)` satisfies the dispersion relation. -/
theorem gammaSq_below_cutoff {ω γ : ℝ} (h : ω ^ 2 ≤ γ ^ 2) :
    gammaSq (I * √(γ ^ 2 - ω ^ 2)) ω = (γ : ℂ) ^ 2 := by
  rw [gammaSq, mul_pow, I_sq, ← ofReal_pow (√_), Real.sq_sqrt (sub_nonneg.2 h)]
  push_cast
  ring

/-- **Below cutoff the field decays** like `e^{-κz}`. -/
theorem norm_guideWave_below_cutoff (κ ω : ℝ) (a : Cross → Fin 3 → ℂ) (x : FourVector)
    (i : Fin 3) :
    ‖guideWave (I * κ) ω a x i‖ = ‖a (crossSection x) i‖ * Real.exp (-(κ * x 3)) := by
  rw [guideWave, norm_mul, phase, norm_exp, phaseExponent_apply]
  congr 2
  simp

/-- **A mode with only `E_z` carries no energy along the tube below cutoff.** -/
theorem meanFlux_modeE_below_cutoff (κ ω : ℝ) (f : Cross → ℂ) (p : Cross) :
    meanFlux (modeE (I * κ) ω f 0 p) (modeB (I * κ) ω f 0 p) 2 = 0 := by
  have hγ : conj (gammaSq (I * κ) ω) = gammaSq (I * κ) ω := by
    simp [gammaSq, mul_pow]
  have h0 : ∀ i : Fin 2, PhysicsMath.Mathematics.partialDeriv i (0 : Cross → ℂ) p = 0 :=
    fun i => PhysicsMath.Mathematics.partialDeriv_const i (0 : ℂ) p
  simp only [meanFlux, modeB_apply, modeE, h0, mul_zero, add_zero, sub_zero, zero_add, zero_sub,
    cross_apply, Pi.star_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.star_def, map_mul, map_div₀, map_neg, hγ, conj_I, conj_ofReal]
  set u := PhysicsMath.Mathematics.partialDeriv 0 f p
  set v := PhysicsMath.Mathematics.partialDeriv 1 f p
  set G := gammaSq (I * κ) ω
  have hG : G.im = 0 := Complex.conj_eq_iff_im.1 hγ
  rw [div_eq_zero_iff]
  left
  have e : I / G * (I * κ * u) * (-I / G * (ω * conj u))
        - I / G * (I * κ * v) * (-I / G * (-(ω * conj v)))
      = I * ((κ * ω : ℝ) : ℂ) / G ^ 2 * ((normSq u + normSq v : ℝ) : ℂ) := by
    push_cast
    rw [← mul_conj, ← mul_conj]
    linear_combination (-(I * κ * ω * (u * conj u + v * conj v) / G ^ 2)) * I_sq
  rw [e]
  have hG' : G = (G.re : ℂ) := Complex.ext rfl (by simp [hG])
  rw [hG']
  simp [← ofReal_pow, div_ofReal_re, mul_re, div_ofReal_im]

/-- **A mode with only `B_z` carries no energy along the tube below cutoff.** -/
theorem meanFlux_modeB_below_cutoff (κ ω : ℝ) (g : Cross → ℂ) (p : Cross) :
    meanFlux (modeE (I * κ) ω 0 g p) (modeB (I * κ) ω 0 g p) 2 = 0 := by
  have hγ : conj (gammaSq (I * κ) ω) = gammaSq (I * κ) ω := by
    simp [gammaSq, mul_pow]
  have h0 : ∀ i : Fin 2, PhysicsMath.Mathematics.partialDeriv i (0 : Cross → ℂ) p = 0 :=
    fun i => PhysicsMath.Mathematics.partialDeriv_const i (0 : ℂ) p
  simp only [meanFlux, modeB_apply, modeE, h0, mul_zero, add_zero, sub_zero, zero_add, zero_sub,
    cross_apply, Pi.star_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.star_def, map_mul, map_div₀, hγ, conj_I, conj_ofReal]
  set u := PhysicsMath.Mathematics.partialDeriv 0 g p
  set v := PhysicsMath.Mathematics.partialDeriv 1 g p
  set G := gammaSq (I * κ) ω
  have hG : G.im = 0 := Complex.conj_eq_iff_im.1 hγ
  rw [div_eq_zero_iff]
  left
  have e : I / G * (ω * v) * (-I / G * (-I * κ * conj v))
        - I / G * (-(ω * u)) * (-I / G * (-I * κ * conj u))
      = I * ((-(κ * ω) : ℝ) : ℂ) / G ^ 2 * ((normSq u + normSq v : ℝ) : ℂ) := by
    push_cast
    rw [← mul_conj, ← mul_conj]
    linear_combination (I * κ * ω * (u * conj u + v * conj v) / G ^ 2) * I_sq
  rw [e]
  have hG' : G = (G.re : ℂ) := Complex.ext rfl (by simp [hG])
  rw [hG']
  simp [← ofReal_pow, div_ofReal_re, mul_re, div_ofReal_im]

end PhysicsMath.Electromagnetism.GuidedWaves
