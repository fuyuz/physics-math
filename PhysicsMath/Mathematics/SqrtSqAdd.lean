module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The function `√(x² + h²)`

Its derivative is `x/√(x² + h²)`, which grows strictly for `h ≠ 0`. Pure analysis; no physical
assumption is used.

## Main results
- `hasDerivAt_sqrt_sq_add`, `strictMono_div_sqrt`
-/

@[expose] public section

open Real

namespace PhysicsMath.Mathematics

/-- The derivative of the distance `√(x² + h²)`. -/
theorem hasDerivAt_sqrt_sq_add {h : ℝ} (hh : h ≠ 0) (s : ℝ) :
    HasDerivAt (fun x => √(x ^ 2 + h ^ 2)) (s / √(s ^ 2 + h ^ 2)) s := by
  have hpos : 0 < s ^ 2 + h ^ 2 := by positivity
  refine (((hasDerivAt_pow 2 s).add_const (h ^ 2)).sqrt hpos.ne').congr_deriv ?_
  have := (Real.sqrt_pos.2 hpos).ne'
  push_cast
  field_simp

/-- `s/√(s² + h²)`, the sine of the angle of incidence, grows with `s`. -/
theorem strictMono_div_sqrt {h : ℝ} (hh : h ≠ 0) :
    StrictMono fun s : ℝ => s / √(s ^ 2 + h ^ 2) := by
  have hpos : ∀ s : ℝ, 0 < s ^ 2 + h ^ 2 := fun s => by positivity
  refine strictMono_of_deriv_pos fun s => ?_
  have hr := Real.sqrt_pos.2 (hpos s)
  have hd := (hasDerivAt_id s).fun_div (hasDerivAt_sqrt_sq_add hh s) hr.ne'
  simp only [id] at hd
  rw [hd.deriv]
  refine div_pos ?_ (pow_pos hr 2)
  have h2 : s * (s / √(s ^ 2 + h ^ 2)) = s ^ 2 / √(s ^ 2 + h ^ 2) := by ring
  rw [one_mul, h2, sub_pos, div_lt_iff₀ hr, Real.mul_self_sqrt (hpos s).le]
  exact lt_add_of_pos_right _ (by positivity)

end PhysicsMath.Mathematics
