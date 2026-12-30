module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# Derivatives of sines, cosines and exponentials of a scaled variable

The derivatives of `sin (k x)`, `cos (k x)` and `exp (c x)`, which are needed again and again.
Pure analysis; no physical assumption is used.

## Main results
- `hasDerivAt_sin_const_mul`, `hasDerivAt_cos_const_mul`, `hasDerivAt_cexp_const_mul`
- `hasDerivAt_sin_mul`, `hasDerivAt_cos_mul`: the same with an amplitude
-/

@[expose] public section

open Real

namespace PhysicsMath.Mathematics

theorem hasDerivAt_sin_const_mul (k x : ℝ) :
    HasDerivAt (fun y => sin (k * y)) (k * cos (k * x)) x := by
  simpa [mul_comm] using ((hasDerivAt_id' x).const_mul k).sin

theorem hasDerivAt_cos_const_mul (k x : ℝ) :
    HasDerivAt (fun y => cos (k * y)) (-k * sin (k * x)) x := by
  simpa [mul_comm] using ((hasDerivAt_id' x).const_mul k).cos

/-- The complex exponential of a real variable times a complex constant. -/
theorem hasDerivAt_cexp_const_mul (c : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => Complex.exp (c * y)) (c * Complex.exp (c * x)) x := by
  simpa [mul_comm] using ((hasDerivAt_id' x).ofReal_comp.const_mul c).cexp

theorem hasDerivAt_sin_mul (a k x : ℝ) :
    HasDerivAt (fun y => a * sin (k * y)) (a * k * cos (k * x)) x :=
  ((hasDerivAt_sin_const_mul k x).const_mul a).congr_deriv (by ring)

theorem hasDerivAt_cos_mul (a k x : ℝ) :
    HasDerivAt (fun y => a * cos (k * y)) (-(a * k) * sin (k * x)) x :=
  ((hasDerivAt_cos_const_mul k x).const_mul a).congr_deriv (by ring)

end PhysicsMath.Mathematics
