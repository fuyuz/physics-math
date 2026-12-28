module

public import PhysicsMath.FluidDynamics.HeatConducting.ColemanNoll

/-!
# The entropy production of a heat-conducting fluid

A fluid that obeys the second law produces entropy by viscosity and by heat conduction:
`D / T + k |∇T|² / T²`.

## Physical assumptions
- Those of `Postulates.lean`, and `Fluid.IsAdmissible`, which is equivalent to the second law in
  every process (`Fluid.satisfiesSecondLaw_iff`).

## Main results
- `Fluid.IsAdmissible.entropyProduction_eq`: the entropy production is `D / T + k |∇T|² / T²`
- `Fluid.IsAdmissible.entropy_balance`: the same in conservation form
- `dissipation_eq_zero_iff`: with positive viscosities, `D = 0` ↔ `Gᵀ = -G`
- `Fluid.IsAdmissible.entropyProduction_eq_zero_iff`: with positive coefficients, no entropy is
  produced at an event if and only if `∇T = 0` and `∇v` is antisymmetric there

## References
- L. D. Landau, E. M. Lifshitz, *Fluid Mechanics*, §49
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open PhysicsMath.ContinuumMechanics.Thermodynamics PhysicsMath.FluidDynamics.Viscous
open scoped Matrix

namespace PhysicsMath.FluidDynamics.HeatConducting

/-- With positive shear and bulk viscosity, the dissipation vanishes exactly for the velocity
gradients of rigid motions, `Gᵀ = -G`. -/
theorem dissipation_eq_zero_iff {lam mu : ℝ} (hmu : 0 < mu) (hbulk : 0 < 3 * lam + 2 * mu)
    (G : Matrix (Fin 3) (Fin 3) ℝ) : dissipation lam mu G = 0 ↔ Gᵀ = -G := by
  -- the dissipation of the expansion and that of the shear
  have key : dissipation lam mu G = (3 * lam + 2 * mu) / 3 * G.trace ^ 2
      + mu / 2 * ∑ i, ∑ j,
        (G i j + G j i - if i = j then 2 / 3 * G.trace else 0) ^ 2 := by
    rw [dissipation_eq]
    simp only [Matrix.trace_fin_three, Fin.sum_univ_three, Fin.reduceEq, ite_true, ite_false]
    ring
  constructor
  · intro h
    rw [key] at h
    have h1 : 0 ≤ (3 * lam + 2 * mu) / 3 * G.trace ^ 2 := by
      have := hbulk.le
      positivity
    have hsum : 0 ≤ ∑ i, ∑ j,
        (G i j + G j i - if i = j then 2 / 3 * G.trace else 0) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    obtain ⟨ht, hs⟩ := (add_eq_zero_iff_of_nonneg h1 (mul_nonneg (by positivity) hsum)).1 h
    have htr : G.trace = 0 :=
      (pow_eq_zero_iff two_ne_zero).1 ((mul_eq_zero.1 ht).resolve_left (by positivity))
    have hs0 := (mul_eq_zero.1 hs).resolve_left (by positivity)
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _).1 hs0 i (Finset.mem_univ i)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hi j
      (Finset.mem_univ j)
    rw [pow_eq_zero_iff two_ne_zero, htr, mul_zero, ite_self, sub_zero] at hij
    simp only [Matrix.transpose_apply, Matrix.neg_apply]
    linarith
  · intro h
    have hG : ∀ i j, G j i = -G i j := fun i j => by
      simpa using congrFun₂ h i j
    have htr : G.trace = 0 := by
      have := congrArg Matrix.trace h
      rw [Matrix.trace_transpose, Matrix.trace_neg] at this
      linarith
    have hsym : ∀ i j, G i j + G j i = 0 := fun i j => by rw [hG i j, add_neg_cancel]
    simp [dissipation_eq, htr, hsym]

namespace Fluid

variable {F : Fluid} {ρ T r : ScalarField} {v b : VectorField}

/-- **Entropy production** of a heat-conducting viscous fluid:
`ρ Ds/Dt + ∂_j (q_j / T) - ρ r / T = D / T + k |∇T|² / T²`. -/
theorem IsAdmissible.entropyProduction_eq (hF : F.IsSmooth) (h : F.IsAdmissible)
    (hp : F.IsProcess ρ v T b r) (x : Event) :
    entropyProduction ρ (F.entropyField ρ T) v (F.heatFlux ρ T) T r x
      = dissipation (F.lam (T x) (ρ x)) (F.mu (T x) (ρ x)) (gradient v x) / T x
        + F.conductivity (T x) (ρ x) * (∑ j, spatialGradient T x j ^ 2) / T x ^ 2 := by
  have hT := (hp.temperature_pos x).ne'
  refine mul_left_cancel₀ hT ?_
  rw [h.temperature_mul_entropyProduction hF hp]
  field_simp

/-- The entropy balance in conservation form:
`∂_t (ρ s) + ∂_j (ρ s v_j + q_j / T) - ρ r / T = D / T + k |∇T|² / T²`. -/
theorem IsAdmissible.entropy_balance (hF : F.IsSmooth) (h : F.IsAdmissible)
    (hp : F.IsProcess ρ v T b r) (x : Event) :
    partialDeriv 0 (fun y => ρ y * F.entropyField ρ T y) x
        + spatialDiv (fun y j => ρ y * F.entropyField ρ T y * v y j + F.heatFlux ρ T y j / T y) x
        - ρ x * r x / T x
      = dissipation (F.lam (T x) (ρ x)) (F.mu (T x) (ρ x)) (gradient v x) / T x
        + F.conductivity (T x) (ρ x) * (∑ j, spatialGradient T x j ^ 2) / T x ^ 2 := by
  rw [entropy_balance_eq
    ((isMassConserved_iff hp.contDiff_density (hp.contDiff_velocity.of_le one_le_two)).1 hp.mass)
    (contDiff_entropyField hF hp.contDiff_density hp.contDiff_temperature hp.density_pos
      hp.temperature_pos)
    (contDiff_heatFlux hF hp.contDiff_density hp.contDiff_temperature hp.density_pos
      hp.temperature_pos)
    (hp.contDiff_temperature.of_le one_le_two) (fun y => (hp.temperature_pos y).ne'),
    h.entropyProduction_eq hF hp]

/-- With positive viscosities and conductivity, no entropy is produced at an event if and only if
the temperature is uniform there and the fluid is locally in rigid motion. -/
theorem IsAdmissible.entropyProduction_eq_zero_iff (hF : F.IsSmooth) (h : F.IsAdmissible)
    (hp : F.IsProcess ρ v T b r) (x : Event) (hmu : 0 < F.mu (T x) (ρ x))
    (hbulk : 0 < 3 * F.lam (T x) (ρ x) + 2 * F.mu (T x) (ρ x))
    (hk : 0 < F.conductivity (T x) (ρ x)) :
    entropyProduction ρ (F.entropyField ρ T) v (F.heatFlux ρ T) T r x = 0
      ↔ spatialGradient T x = 0 ∧ (gradient v x)ᵀ = -gradient v x := by
  have hT := hp.temperature_pos x
  have hsq : 0 ≤ ∑ j, spatialGradient T x j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hzero : ∑ j, spatialGradient T x j ^ 2 = 0 ↔ spatialGradient T x = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _, funext_iff]
    simp
  have hD := (dissipation_nonneg_iff _ _).2 ⟨hmu.le, hbulk.le⟩ (gradient v x)
  rw [h.entropyProduction_eq hF hp, add_eq_zero_iff_of_nonneg (div_nonneg hD hT.le)
    (div_nonneg (mul_nonneg hk.le hsq) (sq_nonneg _)), div_eq_zero_iff, div_eq_zero_iff,
    mul_eq_zero, or_iff_left hT.ne', or_iff_left (pow_ne_zero 2 hT.ne'), or_iff_right hk.ne',
    dissipation_eq_zero_iff hmu hbulk, hzero, and_comm]

end Fluid

end PhysicsMath.FluidDynamics.HeatConducting
