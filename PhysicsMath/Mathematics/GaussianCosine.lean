module

public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The Gaussian average of a shifted cosine

`∫ cos (a η + φ) dγ_v(η) = e^{-a²v/2} cos φ` for the centred normal distribution of variance `v`.

## Main results
- `integral_cos_mul_add`
- `integral_cos_two_mul_add`: `∫ cos 2(φ + η) dγ_v(η) = e^{-2v} cos 2φ`
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace PhysicsMath.Mathematics

/-- The average of `cos (a η + φ)` over a Gaussian `η` of variance `v` is `e^{-a²v/2} cos φ`. -/
theorem integral_cos_mul_add (v : ℝ≥0) (a φ : ℝ) :
    ∫ η, cos (a * η + φ) ∂gaussianReal 0 v = exp (-(a ^ 2 * v / 2)) * cos φ := by
  have h := charFun_gaussianReal (μ := 0) (v := v) a
  rw [charFun_apply_real] at h
  have hi : Integrable (fun x : ℝ => Complex.exp (a * x * Complex.I)) (gaussianReal 0 v) := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun x => ?_)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have h2 := congrArg (fun z => (Complex.exp (φ * Complex.I) * z).re) h
  have hre : ∫ η, cos (a * η + φ) ∂gaussianReal 0 v
      = (∫ x : ℝ, Complex.exp (φ * Complex.I) * Complex.exp (a * x * Complex.I)
          ∂gaussianReal 0 v).re := by
    have h3 := integral_re (hi.const_mul (Complex.exp (φ * Complex.I)))
    simp only [RCLike.re_to_complex] at h3
    rw [← h3]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [← Complex.exp_add, ← Complex.ofReal_mul, ← add_mul, ← Complex.ofReal_add,
      Complex.exp_ofReal_mul_I_re, add_comm]
  rw [hre, integral_const_mul, h2]
  have e : Complex.exp (φ * Complex.I)
        * Complex.exp (a * (0 : ℝ) * Complex.I - (v : ℝ) * a ^ 2 / 2)
      = (exp (-(a ^ 2 * v / 2)) : ℝ) * Complex.exp (φ * Complex.I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [e, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- The average of `cos 2(φ + η)` over a Gaussian `η` of variance `v` is `e^{-2v} cos 2φ`. -/
theorem integral_cos_two_mul_add (v : ℝ≥0) (φ : ℝ) :
    ∫ η, cos (2 * (φ + η)) ∂gaussianReal 0 v = exp (-(2 * v)) * cos (2 * φ) := by
  simp only [mul_add, add_comm (2 * φ)]
  rw [integral_cos_mul_add]
  congr 2
  ring

end PhysicsMath.Mathematics
