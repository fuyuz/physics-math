module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PhysicsMath.ContinuumMechanics.FromParticles.Basic

/-!
# The Gaussian as a weight function

The weight `∏_i exp(-x_i²/2) / √(2π)` satisfies `Averaging`, so the balance laws are not vacuous.

## Physical assumptions
- None.

## References
- R. J. Hardy, *Formulas for determining local properties in molecular-dynamics simulations: shock
  waves*, J. Chem. Phys. **76** (1982) 622
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PhysicsMath.ContinuumMechanics.FromParticles

/-- The Gaussian weight with standard deviation one. -/
noncomputable def gaussianAveraging : Averaging where
  weight r := ∏ i, gaussianPDFReal 0 1 (r i)
  contDiff := by
    refine contDiff_prod fun i _ => ?_
    unfold gaussianPDFReal
    exact contDiff_const.mul (Real.contDiff_exp.comp
      ((((contDiff_pi.1 contDiff_id i).sub contDiff_const).pow 2).neg.div_const _))
  pos _ := Finset.prod_pos fun _ _ => gaussianPDFReal_pos 0 1 _ one_ne_zero
  integrable := Integrable.fintype_prod fun _ => integrable_gaussianPDFReal 0 1
  integral_eq_one := by
    rw [integral_fintype_prod_volume_eq_prod (fun _ => gaussianPDFReal 0 1)]
    simp [integral_gaussianPDFReal_eq_one 0 one_ne_zero]

end PhysicsMath.ContinuumMechanics.FromParticles
