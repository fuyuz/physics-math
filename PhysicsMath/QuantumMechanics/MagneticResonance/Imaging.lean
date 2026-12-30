module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import PhysicsMath.QuantumMechanics.MagneticResonance.Echoes

/-!
# Images from magnetic resonance (Lauterbur)

In a field with the gradient `g` a spin at the position `x` has the frequency `⟨g, x⟩` (in the
rotating frame, units with `γ = 1`). The signal of spins with the density `ρ` at the time `t` is

`∫ ρ x e^{i⟨g, x⟩ t} dx`,

the Fourier transform of the density at the wave vector `k = g t`. Varying the gradient gives all
wave vectors, and the signal determines the density.

## Inputs
The frequency `⟨g, x⟩` of a spin at `x` is an input (the field of a gradient coil); the spins do
not move and do not interact.

## Main definitions
- `kSignal ρ k`, `gradientSignal ρ g t`

## Main results
- `integral_transverse_gradient`: the signal of solutions of Bloch's equations
- `gradientSignal_eq_fourier`: **the signal is the Fourier transform of the density**
- `density_eq_integral_kSignal`: **the reconstruction**
- `eq_of_kSignal_eq`, `measure_eq_of_charFun_eq`: the signal determines the density

## References
- P. C. Lauterbur, *Image Formation by Induced Local Interactions: Examples Employing Nuclear
  Magnetic Resonance*, Nature **242**, 190 (1973)
-/

@[expose] public section

open MeasureTheory Complex Module
open scoped FourierTransform RealInnerProductSpace

namespace PhysicsMath.QuantumMechanics.MagneticResonance

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] {ρ ρ' : V → ℂ}

/-- **The signal at the wave vector `k`** of spins with the density `ρ`. -/
noncomputable def kSignal [FiniteDimensional ℝ V] (ρ : V → ℂ) (k : V) : ℂ :=
  ∫ x, ρ x * cexp (⟪k, x⟫ * I)

/-- The signal at the time `t` in the field gradient `g`: the wave vector is `k = t g`. -/
noncomputable def gradientSignal [FiniteDimensional ℝ V] (ρ : V → ℂ) (g : V) (t : ℝ) : ℂ :=
  kSignal ρ (t • g)

/-- **The signal of the spins**: each follows Bloch's equations with the frequency `⟨g, x⟩`; the
sum over the density is the gradient signal, damped by `e^{-t/T₂}`. -/
theorem integral_transverse_gradient [FiniteDimensional ℝ V] (ρ : V → ℂ) (g : V)
    (T₁ T₂ w₀ t : ℝ) :
    ∫ x, ρ x * (freeEvolution ⟪g, x⟫ T₁ T₂ w₀ t ⟨1, 0, 0⟩).transverse
      = Real.exp (-t / T₂) * gradientSignal ρ g t := by
  rw [gradientSignal, kSignal, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h : (⟨1, 0, 0⟩ : Magnetization).transverse = 1 := by simp [Magnetization.transverse]
  dsimp only
  rw [transverse_freeEvolution, h, real_inner_smul_left, ofReal_mul]
  ring

variable [FiniteDimensional ℝ V]

/-- **The signal is the Fourier transform of the density**, `𝓕 ρ` at `-k/(2π)`. -/
theorem kSignal_eq_fourier (ρ : V → ℂ) (k : V) : kSignal ρ k = 𝓕 ρ ((-(2 * Real.pi)⁻¹) • k) := by
  rw [kSignal, Real.fourier_eq']
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h : -2 * Real.pi * ⟪x, (-(2 * Real.pi)⁻¹) • k⟫ = ⟪k, x⟫ := by
    rw [real_inner_smul_right, real_inner_comm]
    have := Real.pi_ne_zero
    field_simp
  simp only [h, smul_eq_mul, mul_comm (ρ x)]

/-- The gradient signal is the Fourier transform of the density. -/
theorem gradientSignal_eq_fourier (ρ : V → ℂ) (g : V) (t : ℝ) :
    gradientSignal ρ g t = 𝓕 ρ ((-(2 * Real.pi)⁻¹) • t • g) :=
  kSignal_eq_fourier ρ _

/-- **The reconstruction** of a continuous integrable density with an integrable signal:
`ρ x = (2π)^{-d} ∫ S k e^{-i⟨k, x⟩} dk`. -/
theorem density_eq_integral_kSignal (hc : Continuous ρ) (hi : Integrable ρ)
    (hS : Integrable (kSignal ρ)) (x : V) :
    ρ x = ((2 * Real.pi) ^ finrank ℝ V : ℝ)⁻¹ * ∫ k, kSignal ρ k * cexp (-(⟪k, x⟫ * I)) := by
  set R : ℝ := -(2 * Real.pi)⁻¹ with hR
  have hR0 : R ≠ 0 := neg_ne_zero.2 (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero))
  have hF : Integrable (𝓕 ρ) := by
    have e : kSignal ρ = fun k => 𝓕 ρ (R • k) := funext (kSignal_eq_fourier ρ)
    rw [e] at hS
    exact (integrable_comp_smul_iff volume _ hR0).1 hS
  have h1 := congrFun (hc.fourierInv_fourier_eq hi hF) x
  rw [Real.fourierInv_eq'] at h1
  have h2 := Measure.integral_comp_smul (μ := volume)
    (fun ξ => cexp (↑(2 * Real.pi * ⟪ξ, x⟫) * I) • 𝓕 ρ ξ) R
  have e1 : ∀ k : V, cexp (↑(2 * Real.pi * ⟪R • k, x⟫) * I) • 𝓕 ρ (R • k)
      = kSignal ρ k * cexp (-(⟪k, x⟫ * I)) := fun k => by
    have h : 2 * Real.pi * ⟪R • k, x⟫ = -⟪k, x⟫ := by
      rw [real_inner_smul_left, hR]
      have := Real.pi_ne_zero
      field_simp
    rw [h, ← kSignal_eq_fourier, smul_eq_mul, mul_comm, ofReal_neg, neg_mul]
  have e2 : |(R ^ finrank ℝ V)⁻¹| = (2 * Real.pi) ^ finrank ℝ V := by
    rw [abs_inv, abs_pow, hR, abs_neg, abs_inv, abs_of_pos Real.two_pi_pos, inv_pow, inv_inv]
  simp only [e1] at h2
  rw [h2, e2, h1, Complex.real_smul]
  have := ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp

/-- **The signal determines the density**: two continuous integrable densities with the same signal
at all wave vectors are equal. -/
theorem eq_of_kSignal_eq (hc : Continuous ρ) (hc' : Continuous ρ') (hi : Integrable ρ)
    (hi' : Integrable ρ') (h : kSignal ρ = kSignal ρ') : ρ = ρ' := by
  have hmul : ∀ (f : V → ℂ), Integrable f → ∀ k : V,
      Integrable fun x => f x * cexp (⟪k, x⟫ * I) := fun f hf k => by
    refine hf.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun x => ?_)
    rw [norm_exp_ofReal_mul_I]
  have h0 : kSignal (ρ - ρ') = 0 := funext fun k => by
    have e : kSignal (ρ - ρ') k = kSignal ρ k - kSignal ρ' k := by
      simp only [kSignal, Pi.sub_apply, sub_mul]
      exact integral_sub (hmul _ hi k) (hmul _ hi' k)
    rw [e, h, sub_self, Pi.zero_apply]
  funext x
  have h1 := density_eq_integral_kSignal (hc.sub hc') (hi.sub hi')
    (h0 ▸ integrable_zero V ℂ volume) x
  simp only [h0, Pi.zero_apply, zero_mul, integral_zero, mul_zero, Pi.sub_apply] at h1
  exact sub_eq_zero.1 h1

/-- **The signal determines any finite distribution of spins**, e.g. point sources. -/
theorem measure_eq_of_charFun_eq (μ ν : Measure V) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ k : V, ∫ x, cexp (⟪x, k⟫ * I) ∂μ = ∫ x, cexp (⟪x, k⟫ * I) ∂ν) : μ = ν :=
  Measure.ext_of_charFun (funext fun k => by simpa only [charFun_apply] using h k)

end PhysicsMath.QuantumMechanics.MagneticResonance
