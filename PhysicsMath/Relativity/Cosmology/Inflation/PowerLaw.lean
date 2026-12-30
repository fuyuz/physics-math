module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhysicsMath.Relativity.Cosmology.Examples.Flat
public import PhysicsMath.Relativity.Cosmology.Inflation.ScalarField

/-!
# Power-law inflation

For the exponential potential `V(φ) = V₀ e^(-λ √κ φ)` with `λ > 0` there is an exact spatially
flat solution `a = (x⁰)^p`, `φ = √(2p/κ) log x⁰` with `p = 2/λ²` and `V₀ = p (3p - 1)/κ`
(Lucchin and Matarrese). It inflates if and only if `p > 1`.

## Physical assumptions
- Einstein's equation, `SatisfiesEinsteinEquation`, which follows from stationary action
  (`General/Action/StationaryAction.lean`).

## Inputs
The scalar field with the exponential potential, and the symmetric form of the metric.

## Main results
- `satisfiesEinsteinEquation_powerLawInflation`
- `powerLawField_equation`: the field equation holds
- `powerLawInflation_accelerates_iff`: `a'' > 0 ↔ p > 1`

## References
- F. Lucchin, S. Matarrese, *Power-law inflation*, Phys. Rev. D 32, 1316 (1985)
-/

@[expose] public section

open Set PhysicsMath.Relativity.General

namespace PhysicsMath.Relativity.Cosmology

/-- The **exponential potential** `V(φ) = V₀ e^(-λ √κ φ)`. -/
noncomputable def exponentialPotential (V₀ lam κ φ : ℝ) : ℝ :=
  V₀ * Real.exp (-(lam * √κ * φ))

/-- The field `φ = √(2p/κ) log x⁰` of power-law inflation. -/
noncomputable def powerLawField (p κ t : ℝ) : ℝ := √(2 * p / κ) * Real.log t

variable {p κ lam t : ℝ}

theorem hasDerivAt_powerLawField (p κ : ℝ) (ht : t ≠ 0) :
    HasDerivAt (powerLawField p κ) (√(2 * p / κ) * t⁻¹) t :=
  (Real.hasDerivAt_log ht).const_mul _

theorem hasDerivAt_deriv_powerLawField (p κ : ℝ) (ht : 0 < t) :
    HasDerivAt (deriv (powerLawField p κ)) (-(√(2 * p / κ) * (t ^ 2)⁻¹)) t := by
  have h : deriv (powerLawField p κ) =ᶠ[nhds t] fun s => √(2 * p / κ) * s⁻¹ :=
    Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds ht.ne') fun s hs =>
      (hasDerivAt_powerLawField p κ hs).deriv
  exact (((hasDerivAt_inv ht.ne').const_mul _).congr_of_eventuallyEq h).congr_deriv (by ring)

/-- Along the solution the potential is `V₀/(x⁰)²`. -/
theorem exponentialPotential_powerLawField (V₀ : ℝ) (hlam : 0 < lam) (hκ : 0 < κ) (ht : 0 < t) :
    exponentialPotential V₀ lam κ (powerLawField (2 / lam ^ 2) κ t) = V₀ / t ^ 2 := by
  have h : lam * √κ * √(2 * (2 / lam ^ 2) / κ) = 2 := by
    have e : 2 * (2 / lam ^ 2) / κ = (2 / (lam * √κ)) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hκ.le]
      field_simp
    have hs : 0 < √κ := Real.sqrt_pos.2 hκ
    rw [e, Real.sqrt_sq (by positivity)]
    field_simp
  have h2 : -(lam * √κ * (√(2 * (2 / lam ^ 2) / κ) * Real.log t))
      = -(Real.log t + Real.log t) := by
    linear_combination (-Real.log t) * h
  rw [exponentialPotential, powerLawField, h2, Real.exp_neg, Real.exp_add, Real.exp_log ht,
    div_eq_mul_inv, sq]

private theorem deriv_powerLawField_sq (hp : 0 ≤ p) (hκ : 0 < κ) (ht : 0 < t) :
    deriv (powerLawField p κ) t ^ 2 = 2 * p / (κ * t ^ 2) := by
  rw [(hasDerivAt_powerLawField p κ ht.ne').deriv, mul_pow,
    Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hp) hκ.le), inv_pow]
  field_simp

/-- The Friedmann equations hold along the power-law solution. -/
theorem friedmannEquations_powerLawInflation (hlam : 0 < lam) (hκ : 0 < κ) (ht : 0 < t) :
    let p := 2 / lam ^ 2
    let V := exponentialPotential (p * (3 * p - 1) / κ) lam κ
    FriedmannEquations (powerScaleFactor p) 0 0 κ (fieldEnergyDensity V (powerLawField p κ))
      (fieldPressure V (powerLawField p κ)) t := by
  intro p V
  have hp : 0 ≤ p := by positivity
  have hV : V (powerLawField p κ t) = p * (3 * p - 1) / κ / t ^ 2 :=
    exponentialPotential_powerLawField _ hlam hκ ht
  have ha := (powerScaleFactor p).ne_zero (t := t) ht
  obtain ⟨h1, h2⟩ := powerScaleFactor_deriv p ht
  have ht' := ht.ne'
  have hκ' := hκ.ne'
  constructor
  · rw [h1, fieldEnergyDensity, deriv_powerLawField_sq hp hκ ht, hV]
    field_simp
    ring
  · rw [h1, h2, fieldPressure, deriv_powerLawField_sq hp hκ ht, hV]
    field_simp
    ring

/-- **Power-law inflation solves Einstein's equation**: with `p = 2/λ²` and
`V₀ = p (3p - 1)/κ` the scale factor `(x⁰)^p` and the field `√(2p/κ) log x⁰` in the potential
`V₀ e^(-λ √κ φ)` satisfy `G_μν = κ T_μν`. -/
theorem satisfiesEinsteinEquation_powerLawInflation (hlam : 0 < lam) (hκ : 0 < κ) :
    let p := 2 / lam ^ 2
    let V := exponentialPotential (p * (3 * p - 1) / κ) lam κ
    SatisfiesEinsteinEquation (flrwMetric (powerScaleFactor p) 0) 0 κ
      (scalarStressEnergy (flrwMetric (powerScaleFactor p) 0) V
        fun y => powerLawField p κ (y 0)) := by
  intro p V
  refine (satisfiesEinsteinEquation_scalarField_iff fun t (ht : 0 < t) =>
    (hasDerivAt_powerLawField p κ ht.ne').differentiableAt).2 fun t ht => ?_
  exact friedmannEquations_powerLawInflation hlam hκ ht

/-- The field equation `φ'' + 3 H φ' + V'(φ) = 0` holds along the power-law solution. -/
theorem powerLawField_equation (hlam : 0 < lam) (hκ : 0 < κ) (ht : 0 < t) :
    let p := 2 / lam ^ 2
    let V := exponentialPotential (p * (3 * p - 1) / κ) lam κ
    deriv (deriv (powerLawField p κ)) t
      + 3 * hubbleRate (powerScaleFactor p) t * deriv (powerLawField p κ) t
      + deriv V (powerLawField p κ t) = 0 := by
  intro p V
  have hp : 0 < p := by positivity
  have hφ := hasDerivAt_powerLawField p κ ht.ne'
  have h0 : deriv (powerLawField p κ) t ≠ 0 := by
    rw [hφ.deriv]
    exact mul_ne_zero (Real.sqrt_ne_zero'.2 (by positivity)) (inv_ne_zero ht.ne')
  have hV : DifferentiableAt ℝ V (powerLawField p κ t) := by
    unfold V exponentialPotential
    fun_prop
  refine scalarField_equation (k := 0) (Λ := 0) (a := powerScaleFactor p)
    (fun s hs => friedmannEquations_powerLawInflation hlam hκ hs) hκ.ne' ht
    hφ.differentiableAt ?_ hV.hasDerivAt h0
  exact (hasDerivAt_deriv_powerLawField p κ ht).differentiableAt.hasDerivAt

/-- **Power-law inflation inflates if and only if `p > 1`**. -/
theorem powerLawInflation_accelerates_iff (hp : 0 < p) (ht : 0 < t) :
    0 < deriv (deriv (powerScaleFactor p).toFun) t ↔ 1 < p := by
  have h := (powerScaleFactor p).pos t ht
  have ht2 : 0 < t ^ 2 := pow_pos ht 2
  rw [(powerScaleFactor_deriv p ht).2, div_pos_iff_of_pos_right ht2, mul_pos_iff_of_pos_right h,
    mul_pos_iff_of_pos_left hp, sub_pos]

end PhysicsMath.Relativity.Cosmology
