module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import PhysicsMath.Mathematics.SecondOrderLinear

/-!
# `ψ'' = q ψ` with a constant coefficient

The solutions with the value `y` and the derivative `z` at the point `c`. No physical assumption
is used.

## Main results
- `isSecondOrderSolution_cosh`: `q = κ²`
- `isSecondOrderSolution_cos`: `q = -κ²`
- `isSecondOrderSolution_affine`: `q = 0`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Real

variable (c : ℝ) (y z : ℂ)

private theorem of_hasDerivAt {q : ℝ} {ψ φ : ℝ → ℂ} (h : ∀ x, HasDerivAt ψ (φ x) x)
    (h' : ∀ x, HasDerivAt φ (q • ψ x) x) : IsSecondOrderSolution (fun _ => q) ψ φ :=
  ⟨h, continuous_iff_continuousAt.2 fun x => (h' x).continuousAt, ∅, Set.countable_empty,
    fun x _ => h' x⟩

/-- `y cosh κ(x-c) + z sinh κ(x-c)/κ` solves `ψ'' = κ² ψ`. -/
theorem isSecondOrderSolution_cosh {κ : ℝ} (hκ : κ ≠ 0) :
    IsSecondOrderSolution (fun _ => κ ^ 2)
      (fun x => y * (cosh (κ * (x - c)) : ℂ) + z * ((sinh (κ * (x - c)) / κ : ℝ) : ℂ))
      fun x => y * ((κ * sinh (κ * (x - c)) : ℝ) : ℂ) + z * (cosh (κ * (x - c)) : ℂ) := by
  have d : ∀ x, HasDerivAt (fun x => κ * (x - c)) κ x := fun x => by
    simpa using ((hasDerivAt_id x).sub_const c).const_mul κ
  refine of_hasDerivAt (fun x => ?_) fun x => ?_
  · refine (((d x).cosh.ofReal_comp.const_mul y).add
      (((d x).sinh.div_const κ).ofReal_comp.const_mul z)).congr_deriv ?_
    rw [mul_div_cancel_right₀ _ hκ, mul_comm (sinh _)]
  · refine ((((d x).sinh.const_mul κ).ofReal_comp.const_mul y).add
      ((d x).cosh.ofReal_comp.const_mul z)).congr_deriv ?_
    have : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hκ
    rw [Complex.real_smul]
    push_cast
    field_simp

/-- `y cos κ(x-c) + z sin κ(x-c)/κ` solves `ψ'' = -κ² ψ`. -/
theorem isSecondOrderSolution_cos {κ : ℝ} (hκ : κ ≠ 0) :
    IsSecondOrderSolution (fun _ => -κ ^ 2)
      (fun x => y * (cos (κ * (x - c)) : ℂ) + z * ((sin (κ * (x - c)) / κ : ℝ) : ℂ))
      fun x => y * ((-(κ * sin (κ * (x - c))) : ℝ) : ℂ) + z * (cos (κ * (x - c)) : ℂ) := by
  have d : ∀ x, HasDerivAt (fun x => κ * (x - c)) κ x := fun x => by
    simpa using ((hasDerivAt_id x).sub_const c).const_mul κ
  refine of_hasDerivAt (fun x => ?_) fun x => ?_
  · refine (((d x).cos.ofReal_comp.const_mul y).add
      (((d x).sin.div_const κ).ofReal_comp.const_mul z)).congr_deriv ?_
    rw [mul_div_cancel_right₀ _ hκ, neg_mul, mul_comm (sin _)]
  · refine ((((d x).sin.const_mul κ).fun_neg.ofReal_comp.const_mul y).add
      ((d x).cos.ofReal_comp.const_mul z)).congr_deriv ?_
    have : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hκ
    rw [Complex.real_smul]
    push_cast
    field_simp
    ring

/-- `y + z (x - c)` solves `ψ'' = 0`. -/
theorem isSecondOrderSolution_affine :
    IsSecondOrderSolution (fun _ => (0 : ℝ)) (fun x => y + z * ((x - c : ℝ) : ℂ))
      fun _ => z := by
  refine of_hasDerivAt (fun x => ?_) fun x => ?_
  · simpa using ((((hasDerivAt_id x).sub_const c).ofReal_comp.const_mul z).const_add y)
  · rw [zero_smul]
    exact hasDerivAt_const x z

end PhysicsMath.Mathematics
