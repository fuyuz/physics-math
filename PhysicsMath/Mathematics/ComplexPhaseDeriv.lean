module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Derivatives of complex exponential waves `c e^{i(qx - b)}`

Pure analysis; no physical assumption is used.

## Main results
- `deriv_mul_cexp`, `contDiff_mul_cexp`, `deriv_deriv_two_waves`
-/

@[expose] public section

open Complex

namespace PhysicsMath.Mathematics

/-- The derivative of `c e^{i q x}` with respect to `x`. -/
theorem deriv_mul_cexp (c : ℂ) (q b : ℝ) :
    (deriv fun x : ℝ => c * cexp (I * (q * x - b)))
      = fun x : ℝ => I * q * c * cexp (I * (q * x - b)) := by
  funext x
  have h : HasDerivAt (fun x : ℝ => I * ((q : ℂ) * x - b)) (I * q) x := by
    simpa using (((hasDerivAt_id x).ofReal_comp.const_mul (q : ℂ)).sub_const (b : ℂ)).const_mul I
  rw [(h.cexp.const_mul c).deriv]
  ring

/-- `c e^{i(qx - b)}` is smooth. -/
theorem contDiff_mul_cexp (c : ℂ) (q b : ℝ) :
    ContDiff ℝ 4 fun x : ℝ => c * cexp (I * (q * x - b)) :=
  contDiff_const.mul ((contDiff_const.mul
    ((contDiff_const.mul ofRealCLM.contDiff).sub contDiff_const)).cexp)

/-- The second derivative of a sum of two waves. -/
theorem deriv_deriv_two_waves (a c : ℂ) (p r b : ℝ) :
    (deriv (deriv fun x : ℝ => a * cexp (I * (p * x - b)) + c * cexp (I * (r * x - b))))
      = fun x : ℝ => -(p : ℂ) ^ 2 * a * cexp (I * (p * x - b))
        + -(r : ℂ) ^ 2 * c * cexp (I * (r * x - b)) := by
  have step : ∀ a c : ℂ,
      (deriv fun x : ℝ => a * cexp (I * (p * x - b)) + c * cexp (I * (r * x - b)))
        = fun x : ℝ => I * p * a * cexp (I * (p * x - b))
          + I * r * c * cexp (I * (r * x - b)) := by
    intro a c
    funext x
    rw [deriv_fun_add ((contDiff_mul_cexp a p b).differentiable (by norm_num) x)
      ((contDiff_mul_cexp c r b).differentiable (by norm_num) x), deriv_mul_cexp,
      deriv_mul_cexp]
  rw [step, step]
  funext x
  linear_combination ((p : ℂ) ^ 2 * a * cexp (I * (p * x - b))
    + (r : ℂ) ^ 2 * c * cexp (I * (r * x - b))) * I_sq

end PhysicsMath.Mathematics
