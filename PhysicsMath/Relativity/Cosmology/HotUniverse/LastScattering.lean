module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.StatisticalMechanics.IdealGases.BlackBody
public import PhysicsMath.StatisticalMechanics.IdealGases.Bosons

/-!
# The last scattering, and the distributions after it

Light collides with the rate `Γ(t) ≥ 0`. The probability of no collision between `t` and `t₀` is
`e^{-τ}`, `τ = ∫_t^{t₀} Γ`, and the density of the time of the last collision before `t₀` is
`Γ(t) e^{-τ(t)}`. After it the particles stream freely: momenta fall like `1/a` and the occupation
of a mode does not change. Planck's spectrum stays Planck's spectrum with `T ∝ 1/a` although nothing
keeps it in equilibrium, and slow massive particles keep Maxwell's distribution with `T ∝ 1/a²`.

## Physical assumptions
- Free streaming: the occupation of a mode does not change along the motion (Liouville), and the
  frequency of light and the momentum of a free particle fall like `1/a`
  (`Cosmology/Redshift.lean`).

## Inputs
The rate of the collisions; no collisions after the last one.

## Main definitions
- `opticalDepth`, `visibility`

## Main results
- `integral_visibility`: the visibility integrates to `1 - e^{-τ}`
- `deriv_rate_eq_of_isLocalMax_visibility`: at its maximum `Γ' = -Γ²`
- `planck_of_freeStreaming`, `spectralEnergyDensity_redshift`
- `maxwell_of_freeStreaming`

## References
- R. A. Alpher, H. Bethe, G. Gamow, *The Origin of Chemical Elements*, Phys. Rev. 73, 803 (1948)
- L. D. Landau, E. M. Lifshitz, *Statistical Physics*, §63
-/

@[expose] public section

open Real MeasureTheory Set intervalIntegral PhysicsMath.StatisticalMechanics.IdealGases

namespace PhysicsMath.Relativity.Cosmology

variable {Γ : ℝ → ℝ} {t t₀ t₁ : ℝ}

/-- The **optical depth** `τ = ∫_t^{t₀} Γ`: the mean number of collisions between `t` and `t₀`. -/
noncomputable def opticalDepth (Γ : ℝ → ℝ) (t₀ t : ℝ) : ℝ := ∫ s in t..t₀, Γ s

/-- The **visibility** `Γ(t) e^{-τ(t)}`: the density of the time of the last collision before
`t₀`. -/
noncomputable def visibility (Γ : ℝ → ℝ) (t₀ t : ℝ) : ℝ := Γ t * exp (-opticalDepth Γ t₀ t)

theorem hasDerivAt_opticalDepth (hΓ : Continuous Γ) (t₀ t : ℝ) :
    HasDerivAt (opticalDepth Γ t₀) (-Γ t) t :=
  integral_hasDerivAt_left (hΓ.intervalIntegrable _ _) (hΓ.stronglyMeasurableAtFilter _ _)
    hΓ.continuousAt

/-- `e^{-τ}` is the antiderivative of the visibility. -/
theorem hasDerivAt_exp_neg_opticalDepth (hΓ : Continuous Γ) (t₀ t : ℝ) :
    HasDerivAt (fun s => exp (-opticalDepth Γ t₀ s)) (visibility Γ t₀ t) t :=
  (hasDerivAt_opticalDepth hΓ t₀ t).neg.exp.congr_deriv (by
    rw [visibility, neg_neg, mul_comm, Pi.neg_apply])

/-- **The probability that the last collision took place after `t₁`** is `1 - e^{-τ(t₁)}`. -/
theorem integral_visibility (hΓ : Continuous Γ) (t₀ t₁ : ℝ) :
    ∫ t in t₁..t₀, visibility Γ t₀ t = 1 - exp (-opticalDepth Γ t₀ t₁) := by
  have hv : Continuous (visibility Γ t₀) := by
    have h : Continuous (opticalDepth Γ t₀) := continuous_iff_continuousAt.2 fun s =>
      (hasDerivAt_opticalDepth hΓ t₀ s).continuousAt
    exact hΓ.mul h.neg.rexp
  rw [integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_exp_neg_opticalDepth hΓ t₀ s)
    (hv.intervalIntegrable _ _), opticalDepth, integral_same, neg_zero, exp_zero]

/-- **Where the visibility is largest, `Γ' = -Γ²`.** -/
theorem deriv_rate_eq_of_isLocalMax_visibility (hΓ : Continuous Γ)
    (hd : DifferentiableAt ℝ Γ t) (hmax : IsLocalMax (visibility Γ t₀) t) :
    deriv Γ t = -Γ t ^ 2 := by
  have h := hmax.hasDerivAt_eq_zero
    (hd.hasDerivAt.mul (hasDerivAt_exp_neg_opticalDepth hΓ t₀ t))
  have h2 : (deriv Γ t + Γ t ^ 2) * exp (-opticalDepth Γ t₀ t) = 0 := by
    rw [visibility] at h
    linear_combination h
  have := (mul_eq_zero.1 h2).resolve_right (exp_ne_zero _)
  linear_combination this

/-! ### The distributions after the last collision -/

variable {a₁ a₂ T ħ c : ℝ}

/-- **Planck's distribution survives free streaming**, with `T ∝ 1/a`: let the occupation of the
mode of frequency `ω` at the scale factor `a₁` be that of equilibrium at `T`, and let it be carried
to the frequency `ω a₁/a₂` at `a₂`. -/
theorem planck_of_freeStreaming {f₁ f₂ : ℝ → ℝ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hfree : ∀ ω, f₂ (ω * (a₁ / a₂)) = f₁ ω)
    (heq : ∀ ω, f₁ ω = boseOccupation (ħ * ·) T⁻¹ 0 ω) (ω : ℝ) :
    f₂ ω = boseOccupation (ħ * ·) (T * (a₁ / a₂))⁻¹ 0 ω := by
  have hr : a₁ / a₂ ≠ 0 := div_ne_zero ha₁ ha₂
  have h := hfree (ω / (a₁ / a₂))
  rw [div_mul_cancel₀ _ hr, heq] at h
  have e : (T * (a₁ / a₂))⁻¹ * (ħ * ω - 0) = T⁻¹ * (ħ * (ω / (a₁ / a₂)) - 0) := by
    rw [sub_zero, sub_zero, mul_inv]
    ring
  rw [h, boseOccupation, boseOccupation, e]

/-- The spectrum at `T r` and the frequency `ω r` is `r³` times that at `T` and `ω`: the photons of
a frequency interval of width `dω` are diluted by `r³` and each has `r` times the energy. -/
theorem spectralEnergyDensity_redshift {r : ℝ} (hT : 0 < T) (hr0 : 0 < r)
    (hħ : 0 < ħ) {ω : ℝ} (hω : 0 < ω) :
    spectralEnergyDensity ħ c (T * r)⁻¹ (ω * r) = r ^ 3 * spectralEnergyDensity ħ c T⁻¹ ω := by
  rw [spectralEnergyDensity_eq hħ (inv_pos.2 (mul_pos hT hr0)) (mul_pos hω hr0),
    spectralEnergyDensity_eq hħ (inv_pos.2 hT) hω]
  have e : (T * r)⁻¹ * ħ * (ω * r) = T⁻¹ * ħ * ω := by
    rw [mul_inv]
    field_simp
  rw [e]
  have := hT.ne'
  have := hħ.ne'
  rw [mul_inv, mul_pow, mul_pow, mul_pow]
  field_simp

/-- **Maxwell's distribution survives free streaming**, with `T ∝ 1/a²`: momenta of free particles
fall like `1/a`, and `p²/(2MT)` does not change if `T` falls like `1/a²`. -/
theorem maxwell_of_freeStreaming {M z : ℝ} {f₁ f₂ : (Fin 3 → ℝ) → ℝ} (ha₁ : a₁ ≠ 0)
    (ha₂ : a₂ ≠ 0) (hfree : ∀ p, f₂ ((a₁ / a₂) • p) = f₁ p)
    (heq : ∀ p, f₁ p = z * exp (-(∑ i, p i ^ 2) / (2 * M * T))) (p : Fin 3 → ℝ) :
    f₂ p = z * exp (-(∑ i, p i ^ 2) / (2 * M * (T * (a₁ / a₂) ^ 2))) := by
  have hr : a₁ / a₂ ≠ 0 := div_ne_zero ha₁ ha₂
  have h := hfree ((a₁ / a₂)⁻¹ • p)
  rw [smul_inv_smul₀ hr, heq] at h
  have e : -(∑ i, ((a₁ / a₂)⁻¹ • p) i ^ 2) / (2 * M * T)
      = -(∑ i, p i ^ 2) / (2 * M * (T * (a₁ / a₂) ^ 2)) := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [inv_pow]
    ring
  rw [h, e]

end PhysicsMath.Relativity.Cosmology
