module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The error function

`erf x = (2/√π) ∫_0^x e^{-t²} dt`. Pure analysis; no physical assumption is used.

## Main results
- `erf_sub_erf`: a difference as an integral over a rescaled variable
-/

@[expose] public section

open Real MeasureTheory intervalIntegral

namespace PhysicsMath.Mathematics

/-- **The error function** `(2/√π) ∫_0^x e^{-t²} dt`. -/
noncomputable def erf (x : ℝ) : ℝ := 2 / √π * ∫ t in (0 : ℝ)..x, exp (-t ^ 2)

/-- `erf (b/a) - erf (c/a)` is `2/(√π a)` times the integral of `e^{-s²/a²}` from `c` to `b`. -/
theorem erf_sub_erf {a : ℝ} (ha : a ≠ 0) (b c : ℝ) :
    erf (b / a) - erf (c / a) = 2 / (√π * a) * ∫ s in c..b, exp (-s ^ 2 / a ^ 2) := by
  have hi : ∀ x y : ℝ, IntervalIntegrable (fun t => exp (-t ^ 2)) volume x y := fun x y =>
    Continuous.intervalIntegrable (by fun_prop) x y
  have h : ∫ s in c..b, exp (-s ^ 2 / a ^ 2) = a * ∫ t in c / a..b / a, exp (-t ^ 2) := by
    have he : (fun s => exp (-s ^ 2 / a ^ 2)) = fun s => exp (-(s / a) ^ 2) := by
      funext s
      rw [div_pow, neg_div]
    rw [he, integral_comp_div (fun t => exp (-t ^ 2)) ha, smul_eq_mul]
  rw [erf, erf, ← mul_sub, integral_interval_sub_left (hi _ _) (hi _ _), h]
  field_simp

end PhysicsMath.Mathematics
