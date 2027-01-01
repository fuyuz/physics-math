module

public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.DiffusionOnCircle.CostOfClock

/-!
# Constant drift and diffusion coefficient

On a circle of length `ℓ` with the constant drift `f` and the constant diffusion coefficient `T`
the stationary density is `1/ℓ`, the current `J = f/ℓ` and the entropy production `σ = f²/T`.
The function `e^{iκx}` with `κ = 2πn/ℓ` is a mode with `λ = -κ²T - iκf`; it turns `n` times. So for
every `n ≠ 0` and every strength of the driving the three inequalities of `CostOfClock.lean` are
equalities, also for `λ_R > λ_I`.

## Physical assumptions
Those of `Basic.lean`, with constant coefficients.

## Main definitions
- `uniformMode ℓ n`

## Main results
- `isDiffusionMode_uniform`, `modeWinding_uniformMode`
- `entropyProduction_uniform`: `σ = f²/T`
- `entropyProduction_uniform_eq`: **`σ = λ_I²/λ_R = (2πnJ)²/λ_R = 2π |n J λ_I|/λ_R`**

## References
- A. Kolchinsky, *Elementary derivation of the dissipation-coherence bound for stochastic
  oscillators*, Phys. Rev. E **114**, L012104 (2026)
-/

@[expose] public section

open Complex Function

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics.DiffusionOnCircle

open ActiveMatter Mathematics

variable {f T ℓ : ℝ}

theorem isRatchetLandscape_uniform (hℓ : 0 < ℓ) (hT : 0 < T) (f : ℝ) :
    IsRatchetLandscape (fun _ => f) (fun _ => T) ℓ where
  period_pos := hℓ
  continuous_force := continuous_const
  continuous_temperature := continuous_const
  periodic_force _ := rfl
  periodic_temperature _ := rfl
  temperature_pos _ := hT

/-- The stationary density is constant, and the current is `f/ℓ`. -/
theorem isStationaryRatchet_uniform (f T ℓ : ℝ) :
    IsStationaryRatchet (fun _ => f) (fun _ => T) ℓ (fun _ => ℓ⁻¹) (f / ℓ) where
  periodic _ := rfl
  current x := (hasDerivAt_const x _).congr_deriv (by rw [div_eq_mul_inv, sub_self])

theorem integral_uniform (hℓ : 0 < ℓ) : ∫ _ in 0..ℓ, ℓ⁻¹ = 1 := by
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_inv_cancel₀ hℓ.ne']

/-- **The mode** `e^{iκx}` with `κ = 2πn/ℓ`. -/
noncomputable def uniformMode (ℓ : ℝ) (n : ℤ) (x : ℝ) : ℂ :=
  exp ((2 * Real.pi * n / ℓ : ℝ) * I * x)

/-- The exponent `-κ²T - iκf` of this mode, `κ = 2πn/ℓ`. -/
noncomputable def uniformExponent (f T ℓ : ℝ) (n : ℤ) : ℂ :=
  ⟨-((2 * Real.pi * n / ℓ) ^ 2 * T), -(2 * Real.pi * n / ℓ * f)⟩

private theorem hasDerivAt_uniformMode (ℓ : ℝ) (n : ℤ) (x : ℝ) :
    HasDerivAt (uniformMode ℓ n) ((2 * Real.pi * n / ℓ : ℝ) * I * uniformMode ℓ n x) x :=
  (((hasDerivAt_id x).ofReal_comp.const_mul _).cexp).congr_deriv (by
    simp only [id, ofReal_one, mul_one, uniformMode]
    ring)

private theorem periodic_uniformMode (hℓ : ℓ ≠ 0) (n : ℤ) : Periodic (uniformMode ℓ n) ℓ :=
  fun x => by
    have h : ((2 * Real.pi * n / ℓ : ℝ) : ℂ) * I * ((x + ℓ : ℝ) : ℂ)
        = (2 * Real.pi * n / ℓ : ℝ) * I * x + n * (2 * Real.pi * I) := by
      have : (ℓ : ℂ) ≠ 0 := ofReal_ne_zero.2 hℓ
      push_cast
      field_simp
    rw [uniformMode, h, exp_add, exp_int_mul_two_pi_mul_I, mul_one, uniformMode]

theorem isDiffusionMode_uniform (hℓ : 0 < ℓ) (f T : ℝ) (n : ℤ) :
    IsDiffusionMode (fun _ => f) (fun _ => T) ℓ (uniformExponent f T ℓ n) (uniformMode ℓ n)
      fun x => (f - T * ((2 * Real.pi * n / ℓ : ℝ) * I)) * uniformMode ℓ n x where
  ne_zero h := exp_ne_zero _ (congrFun h 0)
  periodic := periodic_uniformMode hℓ.ne' n
  current x := ((hasDerivAt_uniformMode ℓ n x).const_mul _).congr_deriv (by ring)
  continuity x := ((hasDerivAt_uniformMode ℓ n x).const_mul _).congr_deriv (by
    have h : ∀ κ : ℝ, (⟨-(κ ^ 2 * T), -(κ * f)⟩ : ℂ)
        = -((κ ^ 2 * T : ℝ) : ℂ) - ((κ * f : ℝ) : ℂ) * I := fun κ => by
      apply Complex.ext <;> simp [-ofReal_mul, -ofReal_pow]
    rw [uniformExponent, h]
    push_cast
    linear_combination (-(T * (2 * Real.pi * n / ℓ) ^ 2 * uniformMode ℓ n x)) * I_sq)

/-- **The mode turns `n` times.** -/
theorem modeWinding_uniformMode (hℓ : 0 < ℓ) (n : ℤ) : modeWinding ℓ (uniformMode ℓ n) = n := by
  have h := integral_logDeriv_eq (z := fun _ => (2 * Real.pi * n / ℓ : ℝ) * I) continuous_const
    (hasDerivAt_uniformMode ℓ n) (periodic_uniformMode hℓ.ne' n) fun _ => exp_ne_zero _
  rw [intervalIntegral.integral_const, sub_zero, real_smul] at h
  have h1 : (ℓ : ℂ) ≠ 0 := ofReal_ne_zero.2 hℓ.ne'
  have h2 : (n : ℂ) * (2 * Real.pi * I)
      = periodWinding ℓ (uniformMode ℓ n) * (2 * Real.pi * I) := by
    rw [← h]
    push_cast
    field_simp
  exact_mod_cast (mul_right_cancel₀ two_pi_I_ne_zero h2).symm

/-- The entropy production is `f²/T`. -/
theorem entropyProduction_uniform (hℓ : 0 < ℓ) (f T : ℝ) :
    entropyProduction (fun _ => T) (fun _ => ℓ⁻¹) (f / ℓ) ℓ = f ^ 2 / T := by
  rw [entropyProduction, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp

/-- **With constant coefficients the three inequalities are equalities**, for every mode with
`n ≠ 0` and for every drift. -/
theorem entropyProduction_uniform_eq (hℓ : 0 < ℓ) (hT : 0 < T) (f : ℝ) {n : ℤ} (hn : n ≠ 0) :
    entropyProduction (fun _ => T) (fun _ => ℓ⁻¹) (f / ℓ) ℓ
        = (uniformExponent f T ℓ n).im ^ 2 / -(uniformExponent f T ℓ n).re
      ∧ entropyProduction (fun _ => T) (fun _ => ℓ⁻¹) (f / ℓ) ℓ
        = (2 * Real.pi * n * (f / ℓ)) ^ 2 / -(uniformExponent f T ℓ n).re
      ∧ entropyProduction (fun _ => T) (fun _ => ℓ⁻¹) (f / ℓ) ℓ
        = 2 * Real.pi * |n * (f / ℓ) * (uniformExponent f T ℓ n).im|
          / -(uniformExponent f T ℓ n).re := by
  have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
  have h1 : 2 * Real.pi * |n * (f / ℓ) * (uniformExponent f T ℓ n).im|
      = (2 * Real.pi * n * (f / ℓ)) ^ 2 := by
    have e : n * (f / ℓ) * (uniformExponent f T ℓ n).im
        = -(2 * Real.pi * (n * (f / ℓ)) ^ 2) := by
      rw [uniformExponent]
      ring
    rw [e, abs_neg, abs_of_nonneg (by positivity)]
    ring
  rw [h1, entropyProduction_uniform hℓ, uniformExponent]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics.DiffusionOnCircle
