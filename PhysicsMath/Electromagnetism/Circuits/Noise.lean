module

public import PhysicsMath.StatisticalMechanics.BrownianMotion.FluctuationDissipation

/-!
# The noise of a resistance (Johnson and Nyquist)

A resistance at the temperature `T` acts as a source of a random voltage. In a loop with an
inductance `L` the current obeys `L dI = -R I dt + σ dW`, the equation of Langevin with the mass
`L` and the friction `R`. The current keeps the thermal (equipartition) distribution exactly if
`σ² = 2RT`, and then `⟨I²⟩ = T/L`. In a loop with a capacitance the charge obeys
`R dq = -(q/C) dt + σ dW` with the same noise, and `⟨q²⟩ = CT`.

## Physical assumptions
- **Langevin's equation** for the circuit: the random voltage of the resistance is white noise of
  strength `σ`, independent of the initial state. This is an input, taken from the theory of
  Brownian motion (`StatisticalMechanics/BrownianMotion`), where the same equation describes a
  particle.
- In equilibrium the current has the Maxwell distribution with the energy `L I²/2` (equipartition).
- Quantum noise (`ħω ≳ T`) is neglected. Units with `k_B = 1`.

## Main results
- `nyquist_stationary_iff`, `integral_sq_current`
- `hasLaw_charge`, `integral_sq_charge`, `eq_of_stationary_charge`

## Not covered
The spectral density of the noise voltage.

## References
- J. B. Johnson, *Thermal Agitation of Electricity in Conductors*, Phys. Rev. **32**, 97 (1928),
  doi 10.1103/PhysRev.32.97
- H. Nyquist, *Thermal Agitation of Electric Charge in Conductors*, Phys. Rev. **32**, 110 (1928),
  doi 10.1103/PhysRev.32.110
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open PhysicsMath.StatisticalMechanics.BrownianMotion
open scoped NNReal

namespace PhysicsMath.Electromagnetism.Circuits

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} (E : Ensemble P)
  {L R C T σ : ℝ}

/-- The loop with inductance and resistance as a Langevin equation for the current. -/
def rlCircuit (hL : 0 < L) (hR : 0 < R) (σ : ℝ) : Particle :=
  ⟨L, R, σ, hL, hR⟩

/-- The loop with resistance and capacitance as a Langevin equation for the charge. -/
noncomputable def rcCircuit (hR : 0 < R) (hC : 0 < C) (σ : ℝ) : Particle :=
  ⟨R, C⁻¹, σ, hR, inv_pos.2 hC⟩

/-- **Nyquist's theorem**: the thermal distribution of the current is stationary if and only if
the strength of the noise voltage is `σ² = 2RT`, independent of the rest of the circuit. -/
theorem nyquist_stationary_iff (hL : 0 < L) (hR : 0 < R) (hT : 0 ≤ T)
    (h₀ : HasLaw E.initialVelocity (maxwell T L) P) :
    (∀ t, 0 ≤ t → HasLaw (E.velocity (rlCircuit hL hR σ) 0 t) (maxwell T L) P)
      ↔ σ ^ 2 = 2 * R * T :=
  E.maxwell_stationary_iff (rlCircuit hL hR σ) hT h₀

/-- The **mean square of the noise current** is `⟨I²⟩ = T/L`. -/
theorem integral_sq_current (hL : 0 < L) (hR : 0 < R) (hT : 0 ≤ T)
    (h₀ : HasLaw E.initialVelocity (maxwell T L) P) (hσ : σ ^ 2 = 2 * R * T) {t : ℝ}
    (ht : 0 ≤ t) : ∫ ω, E.velocity (rlCircuit hL hR σ) 0 t ω ^ 2 ∂P = T / L := by
  have h := (nyquist_stationary_iff E hL hR hT h₀).2 hσ t ht
  have h1 := h.integral_comp (f := fun x => x ^ 2) (by fun_prop)
  have h2 := integral_kineticEnergy_maxwell hT hL
  rw [integral_div, integral_const_mul] at h2
  refine h1.trans ?_
  have := hL.ne'
  field_simp at h2 ⊢
  linear_combination h2

/-- With the noise `σ² = 2RT` of the resistance, the charge of the capacitor keeps the Gaussian
distribution with the variance `CT`. -/
theorem hasLaw_charge (hR : 0 < R) (hC : 0 < C) (hT : 0 ≤ T) (hσ : σ ^ 2 = 2 * R * T)
    (h₀ : HasLaw E.initialVelocity (maxwell (C * R * T) R) P) {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (E.velocity (rcCircuit hR hC σ) 0 t) (maxwell (C * R * T) R) P := by
  refine (E.maxwell_stationary_iff (rcCircuit hR hC σ)
    (mul_nonneg (mul_nonneg hC.le hR.le) hT) h₀).2 ?_ t ht
  change σ ^ 2 = 2 * C⁻¹ * (C * R * T)
  have := hC.ne'
  rw [hσ]
  field_simp

/-- The **mean square of the noise charge** is `⟨q²⟩ = CT`. -/
theorem integral_sq_charge (hR : 0 < R) (hC : 0 < C) (hT : 0 ≤ T) (hσ : σ ^ 2 = 2 * R * T)
    (h₀ : HasLaw E.initialVelocity (maxwell (C * R * T) R) P) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, E.velocity (rcCircuit hR hC σ) 0 t ω ^ 2 ∂P = C * T := by
  have h := hasLaw_charge E hR hC hT hσ h₀ ht
  have h1 := h.integral_comp (f := fun x => x ^ 2) (by fun_prop)
  have h2 := integral_kineticEnergy_maxwell (mul_nonneg (mul_nonneg hC.le hR.le) hT) hR
  rw [integral_div, integral_const_mul] at h2
  refine h1.trans ?_
  have := hR.ne'
  field_simp at h2 ⊢
  linear_combination h2

/-- **No other distribution of the charge is stationary**. -/
theorem eq_of_stationary_charge (hR : 0 < R) (hC : 0 < C) (hσ : σ ^ 2 = 2 * R * T)
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : ∀ t, 0 ≤ t → HasLaw (E.velocity (rcCircuit hR hC σ) 0 t) μ P) :
    μ = gaussianReal 0 (C * T).toNNReal := by
  rw [E.eq_of_stationary (rcCircuit hR hC σ) h]
  change gaussianReal 0 (σ ^ 2 / (2 * C⁻¹ * R)).toNNReal = _
  have h1 : σ ^ 2 / (2 * C⁻¹ * R) = C * T := by
    have := hC.ne'
    have := hR.ne'
    rw [hσ]
    field_simp
  rw [h1]

end PhysicsMath.Electromagnetism.Circuits
