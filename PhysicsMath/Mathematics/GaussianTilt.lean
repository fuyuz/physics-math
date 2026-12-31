module

public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Exponential tilting of a Gaussian distribution

The normal distribution with the mean `m` and the variance `v`, weighted with `e^{tx}` and
normalized, is the normal distribution with the mean `m + v t` and the same variance. Pure
mathematics; no physical assumption is used.

## Main results
- `gaussianReal_tilted_mul`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

namespace PhysicsMath.Mathematics

/-- **A tilted Gaussian distribution is Gaussian**, with a shifted mean. -/
theorem gaussianReal_tilted_mul (m : ℝ) (v : ℝ≥0) (t : ℝ) :
    (gaussianReal m v).tilted (fun x => t * x) = gaussianReal (m + v * t) v := by
  have hZ : ∫ x, exp (t * x) ∂gaussianReal m v = exp (m * t + v * t ^ 2 / 2) :=
    congrFun mgf_id_gaussianReal t
  rcases eq_or_ne v 0 with rfl | hv
  · simp only [NNReal.coe_zero, zero_mul, add_zero, gaussianReal_zero_var] at hZ ⊢
    rw [zero_div, add_zero] at hZ
    rw [Measure.tilted, hZ, withDensity_congr_ae
      (show (fun x => ENNReal.ofReal (exp (t * x) / exp (m * t))) =ᵐ[Measure.dirac m] 1 by
        rw [ae_dirac_eq]
        refine Filter.eventually_pure.2 ?_
        simp only [Pi.one_apply, mul_comm t, div_self (exp_ne_zero _), ENNReal.ofReal_one]),
      withDensity_one]
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hv
  rw [Measure.tilted, hZ, gaussianReal_of_var_ne_zero m hv,
    ← withDensity_mul _ (measurable_gaussianPDF m v) (by fun_prop),
    gaussianReal_of_var_ne_zero _ hv]
  congr 1
  funext x
  rw [Pi.mul_apply, gaussianPDF, gaussianPDF,
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  rw [gaussianPDFReal, gaussianPDFReal, ← exp_sub, mul_assoc, ← exp_add]
  congr 2
  field_simp
  ring

end PhysicsMath.Mathematics
