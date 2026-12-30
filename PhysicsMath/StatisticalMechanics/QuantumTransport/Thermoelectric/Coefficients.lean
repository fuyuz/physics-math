module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import PhysicsMath.Mathematics.FermiDerivative
public import PhysicsMath.StatisticalMechanics.QuantumTransport.Conductor

/-!
# The thermoelectric coefficients and Onsager's symmetry

A conductor between two reservoirs (`Conductor`) is studied near equilibrium, `μ_L = μ_R = μ` and
`T_L = T_R = T`. The charge current `I` and the heat current `J` are differentiable in the chemical
potential and temperature of one reservoir, and the derivatives are the **kinetic coefficients**

`L n = (1/2π) ∫ 𝒯(E) (E - μ)ⁿ w((E - μ)/T)/T dE`,

with minus the derivative `w` of Fermi's function:

`dI = L 0 dμ_L + L 1 dT_L/T`, `dJ = L 1 dμ_L + L 2 dT_L/T`.

The matrix is symmetric (**Onsager's reciprocal relation**): the current of charge driven by
`dT/T` equals the current of heat driven by `dμ`. It is positive, by Cauchy and Schwarz.

## Physical assumptions
Those of `Conductor`: the reservoirs and the transmission are inputs; the transmission does not
depend on the voltage or the temperature.

Not covered: interactions, inelastic scattering, magnetic fields (Onsager–Casimir for the matrix
of several terminals), phonons.

## Main definitions
- `transportCoefficient 𝒯 μ T n`

## Main results
- `hasStrictFDerivAt_currents`: the derivative of `(I, J)` in `(μ_L, T_L)` at equilibrium
- `onsager_thermoelectric`: `T ∂I/∂T_L = ∂J/∂μ_L`
- `transportCoefficient_sq_le`, `transportCoefficient_sq_lt`: `(L 1)² ≤ L 0 · L 2`

## References
- L. Onsager, *Reciprocal Relations in Irreversible Processes. I.*, Phys. Rev. **37**, 405 (1931)
- U. Sivan, Y. Imry, *Multichannel Landauer formula for thermoelectric transport with application
  to thermopower near the mobility edge*, Phys. Rev. B **33**, 551 (1986)
-/

@[expose] public section

open MeasureTheory Set Filter Real PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.QuantumTransport

/-- The **kinetic coefficient** `L n = (1/2π) ∫ 𝒯(E) (E - μ)ⁿ w((E - μ)/T)/T dE` of the linear
response at the chemical potential `μ` and temperature `T`. The integrand is integrable for a
measurable `𝒯` with values in `[0, 1]` and `T > 0` (`integrable_transportCoefficient`). -/
noncomputable def transportCoefficient (𝒯 : ℝ → ℝ) (μ T : ℝ) (n : ℕ) : ℝ :=
  (2 * π)⁻¹ * ∫ E, 𝒯 E * (E - μ) ^ n * (fermiWeight ((E - μ) / T) / T)

variable {𝒯 : ℝ → ℝ} {μ T : ℝ}

private theorem abs_le_growth (h0 : ∀ E, 0 ≤ 𝒯 E) (h1 : ∀ E, 𝒯 E ≤ 1) :
    ∃ (C : ℝ) (p : ℕ), ∀ x, |𝒯 x| ≤ C * (1 + |x|) ^ p :=
  ⟨1, 0, fun x => by simpa [abs_of_nonneg (h0 x)] using h1 x⟩

private theorem abs_sub_mul_le_growth (h0 : ∀ E, 0 ≤ 𝒯 E) (h1 : ∀ E, 𝒯 E ≤ 1) (ν : ℝ) :
    ∃ (C : ℝ) (p : ℕ), ∀ x, |(x - ν) * 𝒯 x| ≤ C * (1 + |x|) ^ p := by
  refine ⟨1 + |ν|, 1, fun x => ?_⟩
  rw [abs_mul, abs_of_nonneg (h0 x), pow_one]
  refine (mul_le_of_le_one_right (abs_nonneg _) (h1 x)).trans ((abs_sub x ν).trans ?_)
  nlinarith [mul_nonneg (abs_nonneg ν) (abs_nonneg x)]

/-- The integrand of a kinetic coefficient is integrable. -/
theorem integrable_transportCoefficient (hm : Measurable 𝒯) (h0 : ∀ E, 0 ≤ 𝒯 E)
    (h1 : ∀ E, 𝒯 E ≤ 1) (μ : ℝ) (hT : 0 < T) (n : ℕ) :
    Integrable fun E => 𝒯 E * (E - μ) ^ n * (fermiWeight ((E - μ) / T) / T) := by
  have h := (((integrable_thermalMoment hm (abs_le_growth h0 h1) n μ T).comp_div
    hT.ne').comp_sub_right μ).const_mul (T ^ n / T)
  refine h.congr (ae_of_all _ fun E => ?_)
  have e : μ + T * ((E - μ) / T) = E := by
    rw [mul_div_cancel₀ _ hT.ne', add_sub_cancel]
  have hTn : T ^ n ≠ 0 := pow_ne_zero _ hT.ne'
  simp only [e, div_pow]
  field_simp

/-- A kinetic coefficient is a thermal moment of the transmission. -/
theorem transportCoefficient_eq_thermalMoment (𝒯 : ℝ → ℝ) (μ : ℝ) (hT : 0 < T) (n : ℕ) :
    transportCoefficient 𝒯 μ T n = (2 * π)⁻¹ * (T ^ n * thermalMoment 𝒯 n μ T) := by
  rw [transportCoefficient, thermalMoment_eq 𝒯 n μ hT, ← integral_const_mul (T⁻¹),
    ← integral_const_mul (T ^ n)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun E => ?_)
  have hTn : T ^ n ≠ 0 := pow_ne_zero _ hT.ne'
  simp only [div_pow]
  field_simp

private theorem thermalMoment_sub_mul (g : ℝ → ℝ) (j : ℕ) (μ T : ℝ) :
    thermalMoment (fun E => (E - μ) * g E) j μ T = T * thermalMoment g (j + 1) μ T := by
  rw [thermalMoment, thermalMoment, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [add_sub_cancel_left, pow_succ]
  ring

/-! ### The derivative of the currents -/

/-- The charge current is differentiable in the chemical potential and temperature of the left
reservoir. -/
theorem hasStrictFDerivAt_landauerCurrent (hm : Measurable 𝒯) (h0 : ∀ E, 0 ≤ 𝒯 E)
    (h1 : ∀ E, 𝒯 E ≤ 1) (μ : ℝ) (hT : 0 < T) :
    HasStrictFDerivAt (fun q : ℝ × ℝ => landauerCurrent 𝒯 q.1 q.2 μ T)
      (transportCoefficient 𝒯 μ T 0 • ContinuousLinearMap.fst ℝ ℝ ℝ
        + (transportCoefficient 𝒯 μ T 1 / T) • ContinuousLinearMap.snd ℝ ℝ ℝ) (μ, T) := by
  have h := (hasStrictFDerivAt_integral_mul_fermi_sub hm (abs_le_growth h0 h1) μ μ hT
    hT).const_mul (2 * π)⁻¹
  refine h.congr_fderiv ?_
  rw [smul_add, smul_smul, smul_smul, transportCoefficient_eq_thermalMoment 𝒯 μ hT,
    transportCoefficient_eq_thermalMoment 𝒯 μ hT, pow_zero, one_mul, pow_one]
  congr 2
  field_simp

/-- The heat current is differentiable in the chemical potential and temperature of the left
reservoir. -/
theorem hasStrictFDerivAt_heatCurrent (hm : Measurable 𝒯) (h0 : ∀ E, 0 ≤ 𝒯 E)
    (h1 : ∀ E, 𝒯 E ≤ 1) (μ : ℝ) (hT : 0 < T) :
    HasStrictFDerivAt (fun q : ℝ × ℝ => heatCurrent 𝒯 μ q.1 q.2 μ T)
      (transportCoefficient 𝒯 μ T 1 • ContinuousLinearMap.fst ℝ ℝ ℝ
        + (transportCoefficient 𝒯 μ T 2 / T) • ContinuousLinearMap.snd ℝ ℝ ℝ) (μ, T) := by
  have hg : Measurable fun E => (E - μ) * 𝒯 E := (measurable_id.sub_const μ).mul hm
  have h := (hasStrictFDerivAt_integral_mul_fermi_sub hg (abs_sub_mul_le_growth h0 h1 μ) μ μ hT
    hT).const_mul (2 * π)⁻¹
  refine h.congr_fderiv ?_
  rw [smul_add, smul_smul, smul_smul, thermalMoment_sub_mul, thermalMoment_sub_mul,
    transportCoefficient_eq_thermalMoment 𝒯 μ hT, transportCoefficient_eq_thermalMoment 𝒯 μ hT,
    pow_one, Nat.zero_add]
  congr 2
  field_simp

/-- **Linear response**: at equilibrium the derivative of the charge and heat currents in
`(μ_L, T_L)` is given by the symmetric matrix of the kinetic coefficients,
`(dμ, dT) ↦ (L 0 dμ + L 1 dT/T, L 1 dμ + L 2 dT/T)`. -/
theorem hasStrictFDerivAt_currents (hm : Measurable 𝒯) (h0 : ∀ E, 0 ≤ 𝒯 E)
    (h1 : ∀ E, 𝒯 E ≤ 1) (μ : ℝ) (hT : 0 < T) :
    HasStrictFDerivAt
      (fun q : ℝ × ℝ => (landauerCurrent 𝒯 q.1 q.2 μ T, heatCurrent 𝒯 μ q.1 q.2 μ T))
      ((transportCoefficient 𝒯 μ T 0 • ContinuousLinearMap.fst ℝ ℝ ℝ
          + (transportCoefficient 𝒯 μ T 1 / T) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (transportCoefficient 𝒯 μ T 1 • ContinuousLinearMap.fst ℝ ℝ ℝ
          + (transportCoefficient 𝒯 μ T 2 / T) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (μ, T) :=
  (hasStrictFDerivAt_landauerCurrent hm h0 h1 μ hT).prodMk
    (hasStrictFDerivAt_heatCurrent hm h0 h1 μ hT)

private theorem hasDerivAt_fst {F : ℝ × ℝ → ℝ} {a b μ T : ℝ}
    (h : HasStrictFDerivAt F
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) (μ, T)) :
    HasDerivAt (fun m => F (m, T)) a μ := by
  have h' := h.hasFDerivAt.comp_hasDerivAt (f := fun m => (m, T)) μ
    ((hasDerivAt_id μ).prodMk (hasDerivAt_const μ T))
  exact h'.congr_deriv (by simp)

private theorem hasDerivAt_snd {F : ℝ × ℝ → ℝ} {a b μ T : ℝ}
    (h : HasStrictFDerivAt F
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) (μ, T)) :
    HasDerivAt (fun t => F (μ, t)) b T := by
  have h' := h.hasFDerivAt.comp_hasDerivAt (f := fun t => (μ, t)) T
    ((hasDerivAt_const T μ).prodMk (hasDerivAt_id T))
  exact h'.congr_deriv (by simp)

variable (hm : Measurable 𝒯) (h0 : ∀ E, 0 ≤ 𝒯 E) (h1 : ∀ E, 𝒯 E ≤ 1)
include hm h0 h1

/-- `∂I/∂μ_L = L 0`: the conductance. -/
theorem hasDerivAt_landauerCurrent_chemicalPotential (μ : ℝ) (hT : 0 < T) :
    HasDerivAt (fun m => landauerCurrent 𝒯 m T μ T) (transportCoefficient 𝒯 μ T 0) μ :=
  hasDerivAt_fst (F := fun q => landauerCurrent 𝒯 q.1 q.2 μ T)
    (hasStrictFDerivAt_landauerCurrent hm h0 h1 μ hT)

/-- `∂I/∂T_L = L 1 / T`. -/
theorem hasDerivAt_landauerCurrent_temperature (μ : ℝ) (hT : 0 < T) :
    HasDerivAt (fun t => landauerCurrent 𝒯 μ t μ T) (transportCoefficient 𝒯 μ T 1 / T) T :=
  hasDerivAt_snd (F := fun q => landauerCurrent 𝒯 q.1 q.2 μ T)
    (hasStrictFDerivAt_landauerCurrent hm h0 h1 μ hT)

/-- `∂J/∂μ_L = L 1`. -/
theorem hasDerivAt_heatCurrent_chemicalPotential (μ : ℝ) (hT : 0 < T) :
    HasDerivAt (fun m => heatCurrent 𝒯 μ m T μ T) (transportCoefficient 𝒯 μ T 1) μ :=
  hasDerivAt_fst (F := fun q => heatCurrent 𝒯 μ q.1 q.2 μ T)
    (hasStrictFDerivAt_heatCurrent hm h0 h1 μ hT)

/-- `∂J/∂T_L = L 2 / T`. -/
theorem hasDerivAt_heatCurrent_temperature (μ : ℝ) (hT : 0 < T) :
    HasDerivAt (fun t => heatCurrent 𝒯 μ μ t μ T) (transportCoefficient 𝒯 μ T 2 / T) T :=
  hasDerivAt_snd (F := fun q => heatCurrent 𝒯 μ q.1 q.2 μ T)
    (hasStrictFDerivAt_heatCurrent hm h0 h1 μ hT)

/-- **Onsager's reciprocal relation** of thermoelectricity: the current of charge driven by the
thermal force `dT/T` equals the current of heat driven by the force `dμ`. -/
theorem onsager_thermoelectric (μ : ℝ) (hT : 0 < T) :
    T * deriv (fun t => landauerCurrent 𝒯 μ t μ T) T
      = deriv (fun m => heatCurrent 𝒯 μ m T μ T) μ := by
  rw [(hasDerivAt_landauerCurrent_temperature hm h0 h1 μ hT).deriv,
    (hasDerivAt_heatCurrent_chemicalPotential hm h0 h1 μ hT).deriv, mul_div_cancel₀ _ hT.ne']

/-! ### Positivity -/

omit hm h1 in
/-- The coefficients of even order are not negative. -/
theorem transportCoefficient_even_nonneg (μ : ℝ) (hT : 0 < T) (n : ℕ) :
    0 ≤ transportCoefficient 𝒯 μ T (2 * n) := by
  refine mul_nonneg (inv_nonneg.2 two_pi_pos.le) (integral_nonneg fun E => ?_)
  refine mul_nonneg (mul_nonneg (h0 E) ?_) (div_nonneg (fermiWeight_pos _).le hT.le)
  rw [pow_mul]
  positivity

/-- The second moment about the energy `μ + c`: `(1/2π) ∫ 𝒯 (E - μ - c)² w/T` equals
`c² L 0 - 2 c L 1 + L 2`, and its integrand is integrable. -/
theorem transportCoefficient_shift (μ c : ℝ) (hT : 0 < T) :
    (2 * π)⁻¹ * ∫ E, 𝒯 E * (E - μ - c) ^ 2 * (fermiWeight ((E - μ) / T) / T)
      = transportCoefficient 𝒯 μ T 0 * (c * c) + (-2 * transportCoefficient 𝒯 μ T 1) * c
        + transportCoefficient 𝒯 μ T 2 ∧
    Integrable fun E => 𝒯 E * (E - μ - c) ^ 2 * (fermiWeight ((E - μ) / T) / T) := by
  have i := integrable_transportCoefficient hm h0 h1 μ hT
  have i0 := (i 0).const_mul (c * c)
  have i1 := (i 1).const_mul (-2 * c)
  have e : (fun E => 𝒯 E * (E - μ - c) ^ 2 * (fermiWeight ((E - μ) / T) / T))
      = fun E => c * c * (𝒯 E * (E - μ) ^ 0 * (fermiWeight ((E - μ) / T) / T))
        + -2 * c * (𝒯 E * (E - μ) ^ 1 * (fermiWeight ((E - μ) / T) / T))
        + 𝒯 E * (E - μ) ^ 2 * (fermiWeight ((E - μ) / T) / T) := by
    funext E
    ring
  have i01 : Integrable fun E => c * c * (𝒯 E * (E - μ) ^ 0 * (fermiWeight ((E - μ) / T) / T))
      + -2 * c * (𝒯 E * (E - μ) ^ 1 * (fermiWeight ((E - μ) / T) / T)) := i0.add i1
  rw [e]
  refine ⟨?_, i01.add (i 2)⟩
  rw [integral_add i01 (i 2), integral_add i0 i1, integral_const_mul, integral_const_mul,
    transportCoefficient, transportCoefficient, transportCoefficient]
  ring

/-- **Cauchy and Schwarz**: `(L 1)² ≤ L 0 · L 2`. The matrix of the kinetic coefficients is
positive semidefinite. -/
theorem transportCoefficient_sq_le (μ : ℝ) (hT : 0 < T) :
    transportCoefficient 𝒯 μ T 1 ^ 2
      ≤ transportCoefficient 𝒯 μ T 0 * transportCoefficient 𝒯 μ T 2 := by
  have h : discrim (transportCoefficient 𝒯 μ T 0) (-2 * transportCoefficient 𝒯 μ T 1)
      (transportCoefficient 𝒯 μ T 2) ≤ 0 := by
    refine discrim_le_zero fun c => ?_
    rw [← (transportCoefficient_shift hm h0 h1 μ c hT).1]
    refine mul_nonneg (inv_nonneg.2 two_pi_pos.le) (integral_nonneg fun E => ?_)
    exact mul_nonneg (mul_nonneg (h0 E) (sq_nonneg _))
      (div_nonneg (fermiWeight_pos _).le hT.le)
  rw [discrim] at h
  linear_combination h / 4

omit hm h1 in
/-- If the conductor transmits on a set of energies of positive measure, then every integral
`∫ 𝒯 (E - μ - c)ⁿ w` with an even `n` is positive. -/
private theorem integral_shift_pos (ht : 0 < volume {E | 0 < 𝒯 E}) (μ c : ℝ) (hT : 0 < T)
    (n : ℕ) (hi : Integrable fun E => 𝒯 E * (E - μ - c) ^ (2 * n)
      * (fermiWeight ((E - μ) / T) / T)) :
    0 < ∫ E, 𝒯 E * (E - μ - c) ^ (2 * n) * (fermiWeight ((E - μ) / T) / T) := by
  rw [integral_pos_iff_support_of_nonneg (fun E => ?_) hi]
  · have h : {E | 0 < 𝒯 E} \ {μ + c} ⊆ Function.support fun E =>
        𝒯 E * (E - μ - c) ^ (2 * n) * (fermiWeight ((E - μ) / T) / T) := by
      rintro E ⟨hE, hne⟩
      have h : E - μ - c ≠ 0 := by
        rw [sub_sub, sub_ne_zero]
        exact hne
      exact mul_ne_zero (mul_ne_zero (ne_of_gt hE) (pow_ne_zero _ h))
        (div_ne_zero (fermiWeight_pos _).ne' hT.ne')
    refine lt_of_lt_of_le ?_ (measure_mono h)
    rwa [measure_sdiff_null volume_singleton]
  · refine mul_nonneg (mul_nonneg (h0 E) ?_) (div_nonneg (fermiWeight_pos _).le hT.le)
    rw [pow_mul]
    positivity

/-- The conductance `L 0` is positive if the conductor transmits on a set of positive measure. -/
theorem transportCoefficient_zero_pos (ht : 0 < volume {E | 0 < 𝒯 E}) (μ : ℝ) (hT : 0 < T) :
    0 < transportCoefficient 𝒯 μ T 0 := by
  refine mul_pos (inv_pos.2 two_pi_pos) ?_
  have h := integral_shift_pos h0 ht μ 0 hT 0
    (by simpa using integrable_transportCoefficient hm h0 h1 μ hT 0)
  simpa using h

/-- **The inequality of Cauchy and Schwarz is strict** if the conductor transmits on a set of
positive measure: `(L 1)² < L 0 · L 2`. -/
theorem transportCoefficient_sq_lt (ht : 0 < volume {E | 0 < 𝒯 E}) (μ : ℝ) (hT : 0 < T) :
    transportCoefficient 𝒯 μ T 1 ^ 2
      < transportCoefficient 𝒯 μ T 0 * transportCoefficient 𝒯 μ T 2 := by
  have hpos := transportCoefficient_zero_pos hm h0 h1 ht μ hT
  set c := transportCoefficient 𝒯 μ T 1 / transportCoefficient 𝒯 μ T 0 with hc
  have h := mul_pos (inv_pos.2 two_pi_pos) (integral_shift_pos h0 ht μ c hT 1
    (by simpa using (transportCoefficient_shift hm h0 h1 μ c hT).2))
  rw [mul_one, (transportCoefficient_shift hm h0 h1 μ c hT).1] at h
  have e : transportCoefficient 𝒯 μ T 0 * (c * c)
        + -2 * transportCoefficient 𝒯 μ T 1 * c + transportCoefficient 𝒯 μ T 2
      = (transportCoefficient 𝒯 μ T 0 * transportCoefficient 𝒯 μ T 2
          - transportCoefficient 𝒯 μ T 1 ^ 2) / transportCoefficient 𝒯 μ T 0 := by
    rw [hc]
    field_simp
    ring
  rw [e] at h
  exact sub_pos.1 ((div_pos_iff_of_pos_right hpos).1 h)

end PhysicsMath.StatisticalMechanics.QuantumTransport
