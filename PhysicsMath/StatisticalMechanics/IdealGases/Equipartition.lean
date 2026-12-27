module

public import Mathlib.MeasureTheory.Integral.Prod
public import PhysicsMath.Mathematics.GaussianMoment
public import PhysicsMath.StatisticalMechanics.GrandCanonical.Gibbs

/-!
# Equipartition for a quadratic term of the energy

A classical system whose energy is `H = a y² + K z`, where `y ∈ ℝ` is one coordinate or momentum
that does not occur in the rest `K z`, and `a > 0`. The reference measure is `dy dm'(z)`, so `y`
takes all real values. In the canonical state at any `β > 0` the term `a y²` has the mean `T/2`.
The rest of the system is arbitrary, provided that `exp (-β K)` is integrable and `m'` does not
vanish.

## Physical assumptions
- The principle of maximum entropy (`GrandCanonical/Postulates.lean`).

## Main results
- `equipartition`: `⟨a y²⟩ = 1/(2β)`

## References
- L. D. Landau, E. M. Lifshitz, *Statistical Physics*, §44
-/

@[expose] public section

open Real MeasureTheory PhysicsMath.Mathematics PhysicsMath.StatisticalMechanics.GrandCanonical

namespace PhysicsMath.StatisticalMechanics.IdealGases

variable {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω} [SFinite m] {K : Ω → ℝ} {a β : ℝ}

/-- **Equipartition**: a quadratic term `a y²` of the energy, in a variable that occurs nowhere
else, has the mean value `T/2`. -/
theorem equipartition [NeZero m] (ha : 0 < a) (hβ : 0 < β)
    (hK : Integrable (fun z => exp (-β * K z)) m) :
    expectation (volume.prod m) (gibbsDensity (volume.prod m) (fun x => a * x.1 ^ 2 + K x.2) β)
      (fun x => a * x.1 ^ 2) = β⁻¹ / 2 := by
  have hb : 0 < β * a := mul_pos hβ ha
  have hexp : ∀ x : ℝ × Ω, exp (-β * (a * x.1 ^ 2 + K x.2))
      = exp (-(β * a) * x.1 ^ 2) * exp (-β * K x.2) := fun x => by
    rw [← exp_add]; ring_nf
  have hZK : 0 < ∫ z, exp (-β * K z) ∂m := integral_exp_pos hK
  have hZ : statePartitionFunction (volume.prod m) (fun x => a * x.1 ^ 2 + K x.2) β
      = √(π / (β * a)) * ∫ z, exp (-β * K z) ∂m := by
    rw [statePartitionFunction]
    simp only [hexp]
    rw [integral_prod_mul (fun y : ℝ => exp (-(β * a) * y ^ 2)) fun z => exp (-β * K z),
      integral_gaussian]
  have hnum : ∫ x : ℝ × Ω, exp (-β * (a * x.1 ^ 2 + K x.2)) * (a * x.1 ^ 2) ∂volume.prod m
      = a * (√(π / (β * a)) / (2 * (β * a))) * ∫ z, exp (-β * K z) ∂m := by
    have h : ∀ x : ℝ × Ω, exp (-β * (a * x.1 ^ 2 + K x.2)) * (a * x.1 ^ 2)
        = (a * (x.1 ^ 2 * exp (-(β * a) * x.1 ^ 2))) * exp (-β * K x.2) := fun x => by
      rw [hexp]; ring
    simp only [h]
    rw [integral_prod_mul (fun y : ℝ => a * (y ^ 2 * exp (-(β * a) * y ^ 2)))
      fun z => exp (-β * K z), integral_const_mul, integral_sq_mul_exp_neg_mul_sq hb]
  simp only [expectation, gibbsDensity, div_mul_eq_mul_div]
  rw [integral_div, hnum, hZ]
  have h1 : √(π / (β * a)) ≠ 0 := (sqrt_pos.mpr (div_pos pi_pos hb)).ne'
  generalize ∫ z, exp (-β * K z) ∂m = Z at hZK ⊢
  have h2 := hZK.ne'
  have h3 := ha.ne'
  have h4 := hβ.ne'
  field_simp

end PhysicsMath.StatisticalMechanics.IdealGases
