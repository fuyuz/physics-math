module

public import Mathlib.Probability.Distributions.Exponential

/-!
# The exponential distribution of mean one

Its integrals and the probability of its tail.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace PhysicsMath.Mathematics

theorem isProbabilityMeasure_expMeasure_one : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure one_pos

/-- Integrals over the exponential distribution of mean `1`. -/
theorem lintegral_expMeasure_one (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y, f y ∂expMeasure 1 = ∫⁻ y in Ioi 0, ENNReal.ofReal (exp (-y)) * f y := by
  have hm : Measurable (exponentialPDF 1) :=
    (measurable_exponentialPDFReal 1).ennreal_ofReal
  have h : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl
  rw [h, lintegral_withDensity_eq_lintegral_mul _ hm hf, ← setLIntegral_congr Ioi_ae_eq_Ici.symm,
    ← lintegral_indicator measurableSet_Ici]
  refine lintegral_congr fun y => ?_
  by_cases hy : 0 ≤ y
  · rw [indicator_of_mem (mem_Ici.mpr hy), Pi.mul_apply, exponentialPDF_of_nonneg hy, one_mul,
      one_mul]
  · rw [indicator_of_notMem (notMem_Ici.mpr (not_le.mp hy)), Pi.mul_apply,
      exponentialPDF_of_neg (not_le.mp hy), zero_mul]

/-- The exponential variable of mean `1` exceeds `a ≥ 0` with probability `e^{-a}`. -/
theorem expMeasure_one_Ioi {a : ℝ} (ha : 0 ≤ a) :
    expMeasure 1 (Ioi a) = ENNReal.ofReal (exp (-a)) := by
  have := isProbabilityMeasure_expMeasure_one
  have h : expMeasure 1 (Iic a) = ENNReal.ofReal (1 - exp (-a)) := by
    rw [← ofReal_cdf, cdf_expMeasure_eq one_pos, ite_eq_left ha, one_mul]
  have h1 : exp (-a) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr ha)
  rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, h, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (sub_nonneg.mpr h1), sub_sub_cancel]

/-- The exponential variable is positive. -/
theorem ae_pos_expMeasure_one : ∀ᵐ y ∂expMeasure 1, 0 < y := by
  have := isProbabilityMeasure_expMeasure_one
  have h0 : expMeasure 1 (Iic 0) = 0 := by
    rw [← ofReal_cdf, cdf_expMeasure_eq one_pos, ite_eq_left le_rfl]
    simp
  rw [ae_iff]
  simpa only [not_lt, Iic_def] using h0

end PhysicsMath.Mathematics
