module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exponential solutions of linear equations on a half-line

A function with `f' = c f` on an open interval is a multiple of `e^(c x)` there, also at the end
point if it is continuous. Pure analysis; no physical assumption is used.

## Main results
- `exists_eq_mul_exp`: `f = K e^(c x)` on an open preconnected set
- `eq_mul_exp_Iic`, `eq_mul_exp_Ici`: on a closed half-line that ends at `0`
-/

@[expose] public section

open Complex Set
open scoped Topology

namespace PhysicsMath.Mathematics

/-- A solution of `f' = c f` on an open preconnected set is `K e^(c x)` there. -/
theorem exists_eq_mul_exp {I : Set ℝ} (hI : IsOpen I) (hI' : IsPreconnected I) {f : ℝ → ℂ} {c : ℂ}
    (hf : ∀ x ∈ I, HasDerivAt f (c * f x) x) : ∃ K : ℂ, ∀ x ∈ I, f x = K * cexp (c * x) := by
  have hd : ∀ x ∈ I, HasDerivAt (fun x : ℝ => f x * cexp (-(c * x))) 0 x := fun x hx => by
    have h : HasDerivAt (fun x : ℝ => -(c * x)) (-c) x := by
      simpa using ((hasDerivAt_id (x : ℂ)).comp_ofReal.const_mul c).fun_neg
    exact ((hf x hx).mul h.cexp).congr_deriv (by ring)
  obtain ⟨K, hK⟩ := hI.exists_is_const_of_deriv_eq_zero hI'
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hd x hx).deriv)
  refine ⟨K, fun x hx => ?_⟩
  rw [← hK x hx, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-- A continuous function with `f' = c f` for `x < 0` is `f(0) e^(c x)` for `x ≤ 0`. -/
theorem eq_mul_exp_Iic {f : ℝ → ℂ} {c : ℂ} (hc : Continuous f)
    (hf : ∀ x < 0, HasDerivAt f (c * f x) x) : ∀ x ≤ 0, f x = f 0 * cexp (c * x) := by
  obtain ⟨K, hK⟩ := exists_eq_mul_exp isOpen_Iio isPreconnected_Iio (I := Iio 0) hf
  have h : EqOn f (fun x : ℝ => K * cexp (c * x)) (closure (Iio 0)) :=
    EqOn.closure hK hc (by fun_prop)
  rw [closure_Iio] at h
  have h0 := h self_mem_Iic
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h0
  exact fun x hx => h0 ▸ h hx

/-- A continuous function with `f' = c f` for `x > 0` is `f(0) e^(c x)` for `x ≥ 0`. -/
theorem eq_mul_exp_Ici {f : ℝ → ℂ} {c : ℂ} (hc : Continuous f)
    (hf : ∀ x > 0, HasDerivAt f (c * f x) x) : ∀ x ≥ 0, f x = f 0 * cexp (c * x) := by
  obtain ⟨K, hK⟩ := exists_eq_mul_exp isOpen_Ioi isPreconnected_Ioi (I := Ioi 0) hf
  have h : EqOn f (fun x : ℝ => K * cexp (c * x)) (closure (Ioi 0)) :=
    EqOn.closure hK hc (by fun_prop)
  rw [closure_Ioi] at h
  have h0 := h self_mem_Ici
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h0
  exact fun x hx => h0 ▸ h hx

end PhysicsMath.Mathematics
