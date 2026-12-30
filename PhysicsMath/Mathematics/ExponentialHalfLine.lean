module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exponential solutions on half-lines and their gluing

A function with `f' = c f` on an open interval is a multiple of `e^(c x)` there, also at the end
point if it is continuous. Pure analysis; no physical assumption is used.

## Main results
- `exists_eq_mul_exp`: `f = K e^(c x)` on an open preconnected set
- `eq_mul_exp_Iic`, `eq_mul_exp_Ici`: on a closed half-line that ends at `0`
- `hasDerivAt_two_waves`, `continuous_ite_nonpos`, `hasDerivAt_ite_nonpos_of_neg`,
  `hasDerivAt_ite_nonpos_of_pos`: waves on two half-lines, glued at `0`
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

/-- The derivative of the two waves `c e^(ikx) + d e^(-ikx)`. -/
theorem hasDerivAt_two_waves (c d k : ℂ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => c * cexp (I * k * x) + d * cexp (-(I * k * x)))
      (I * k * (c * cexp (I * k * x) - d * cexp (-(I * k * x)))) x := by
  have h : HasDerivAt (fun x : ℝ => I * k * x) (I * k) x := by
    simpa using (hasDerivAt_id (x : ℂ)).comp_ofReal.const_mul (I * k)
  exact ((h.cexp.const_mul c).add (h.fun_neg.cexp.const_mul d)).congr_deriv (by ring)

/-- Two continuous functions that agree at `0`, glued there, give a continuous function. -/
theorem continuous_ite_nonpos {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h0 : f 0 = g 0) : Continuous fun x => if x ≤ 0 then f x else g x :=
  hf.if_le hg continuous_id continuous_const fun x (hx : x = 0) => by rw [hx, h0]

/-- Left of the gluing point the glued function has the derivative of the left one. -/
theorem hasDerivAt_ite_nonpos_of_neg {f g : ℝ → ℂ} {d : ℂ} {x : ℝ} (h : HasDerivAt f d x)
    (hx : x < 0) : HasDerivAt (fun x => if x ≤ 0 then f x else g x) d x := by
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hx] with y hy
  exact ite_eq_left (le_of_lt hy)

/-- Right of the gluing point the glued function has the derivative of the right one. -/
theorem hasDerivAt_ite_nonpos_of_pos {f g : ℝ → ℂ} {d : ℂ} {x : ℝ} (h : HasDerivAt g d x)
    (hx : 0 < x) : HasDerivAt (fun x => if x ≤ 0 then f x else g x) d x := by
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact ite_eq_right (not_le.2 hy)

end PhysicsMath.Mathematics
