module

public import Mathlib.LinearAlgebra.CrossProduct
public import PhysicsMath.Optics.Interfaces.Energy

/-!
# Mean energy density and energy flux of a monochromatic field

For the real fields `E = Re(e e^{-iωt})`, `B = Re(b e^{-iωt})` the averages over a period of the
energy density `(E² + B²)/2` and of the Poynting vector `E × B` of Maxwell's theory
(`Electromagnetism/Radiation/Poynting.lean`, Heaviside–Lorentz units, `c = 1`) are
`(|e|² + |b|²)/4` and `Re(e × b̄)/2`.

## Physical assumptions
- None beyond the Maxwell theory, whose energy density and flux these are.

## Main definitions
- `meanEnergy e b`, `meanFlux e b`

## Main results
- `average_energy`, `average_flux`

## References
- J. D. Jackson, *Classical Electrodynamics*, §6.9
-/

@[expose] public section

open Complex Matrix PhysicsMath.Optics.Interfaces
open scoped ComplexConjugate Real

namespace PhysicsMath.Electromagnetism.GuidedWaves

/-- The mean energy density `(|e|² + |b|²)/4` of the fields with the complex amplitudes `e`,
`b`. -/
noncomputable def meanEnergy (e b : Fin 3 → ℂ) : ℝ :=
  (∑ i, normSq (e i) + ∑ i, normSq (b i)) / 4

/-- The mean energy flux `Re(e × b̄)/2`. -/
noncomputable def meanFlux (e b : Fin 3 → ℂ) : Fin 3 → ℝ :=
  fun i => ((e ⨯₃ star b) i).re / 2

/-- The real field with the complex amplitude `a` at the time `t`. -/
noncomputable def realField (ω : ℝ) (a : Fin 3 → ℂ) (t : ℝ) : Fin 3 → ℝ :=
  fun i => (a i * exp (-(I * ω * t))).re

private theorem continuous_realField (ω : ℝ) (a : Fin 3 → ℂ) (i : Fin 3) :
    Continuous fun t => realField ω a t i := by
  unfold realField
  fun_prop

private theorem average_mul {ω : ℝ} (hω : ω ≠ 0) (a b : Fin 3 → ℂ) (i j : Fin 3) :
    (2 * π / ω)⁻¹ * ∫ t in (0 : ℝ)..2 * π / ω, realField ω a t i * realField ω b t j
      = (a i * conj (b j)).re / 2 :=
  timeAverage_re_mul_re hω (a i) (b j)

private theorem intervalIntegrable_mul (ω : ℝ) (a b : Fin 3 → ℂ) (i j : Fin 3) (u v : ℝ) :
    IntervalIntegrable (fun t => realField ω a t i * realField ω b t j) MeasureTheory.volume u v :=
  ((continuous_realField ω a i).mul (continuous_realField ω b j)).intervalIntegrable _ _

/-- **The mean energy flux** is the average over a period of the Poynting vector. -/
theorem average_flux {ω : ℝ} (hω : ω ≠ 0) (e b : Fin 3 → ℂ) (i : Fin 3) :
    (2 * π / ω)⁻¹ * ∫ t in (0 : ℝ)..2 * π / ω, (realField ω e t ⨯₃ realField ω b t) i
      = meanFlux e b i := by
  have key : ∀ j k : Fin 3, (2 * π / ω)⁻¹ * ∫ t in (0 : ℝ)..2 * π / ω,
      (realField ω e t j * realField ω b t k - realField ω e t k * realField ω b t j)
      = (e j * conj (b k) - e k * conj (b j)).re / 2 := by
    intro j k
    rw [intervalIntegral.integral_sub (intervalIntegrable_mul ..) (intervalIntegrable_mul ..),
      mul_sub, average_mul hω, average_mul hω, sub_re]
    ring
  fin_cases i <;> simp only [meanFlux, cross_apply, Pi.star_apply] <;> exact key _ _

/-- **The mean energy density** is the average over a period of `(E² + B²)/2`. -/
theorem average_energy {ω : ℝ} (hω : ω ≠ 0) (e b : Fin 3 → ℂ) :
    (2 * π / ω)⁻¹ * ∫ t in (0 : ℝ)..2 * π / ω,
        (∑ i, realField ω e t i * realField ω e t i
          + ∑ i, realField ω b t i * realField ω b t i) / 2
      = meanEnergy e b := by
  have key : ∀ a : Fin 3 → ℂ, (2 * π / ω)⁻¹ * ∫ t in (0 : ℝ)..2 * π / ω,
      ∑ i, realField ω a t i * realField ω a t i = ∑ i, normSq (a i) / 2 := by
    intro a
    rw [intervalIntegral.integral_finsetSum fun i _ => intervalIntegrable_mul .., Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [average_mul hω, mul_conj, ofReal_re]
  have hi : ∀ a : Fin 3 → ℂ, IntervalIntegrable
      (fun t => ∑ i, realField ω a t i * realField ω a t i) MeasureTheory.volume 0
      (2 * π / ω) := fun a =>
    (continuous_finsetSum _ fun i _ =>
      (continuous_realField ω a i).mul (continuous_realField ω a i)).intervalIntegrable _ _
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add (hi e) (hi b), meanEnergy,
    ← mul_div_assoc, mul_add, key, key, ← Finset.sum_div, ← Finset.sum_div]
  ring

end PhysicsMath.Electromagnetism.GuidedWaves
