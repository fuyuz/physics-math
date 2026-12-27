module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# Polynomials times a Gaussian are Schwartz functions

For `c > 0` and a complex polynomial `P`, the function `x ↦ P(x) e^{-cx²}` is a Schwartz function.
Pure mathematics; no physical assumption is used.

## Main definitions
- `polyGaussian hc`: the linear map `P ↦ (x ↦ P(x) e^{-cx²})` into Schwartz space
-/

@[expose] public section

open Polynomial Filter
open scoped Topology ContDiff SchwartzMap

namespace PhysicsMath.Mathematics

variable {c : ℝ}

/-- The function `x ↦ P(x) e^{-cx²}`. -/
noncomputable def polyGaussianFun (c : ℝ) (P : ℂ[X]) (x : ℝ) : ℂ :=
  P.eval (x : ℂ) * Complex.exp (-c * x ^ 2)

/-- The polynomial factor of the derivative of `P(x) e^{-cx²}`. -/
noncomputable def gaussianDerivPoly (c : ℝ) (P : ℂ[X]) : ℂ[X] :=
  derivative P - C (2 * c : ℂ) * X * P

/-- The derivative of `P(x) e^{-cx²}`. -/
theorem hasDerivAt_polyGaussianFun (c : ℝ) (P : ℂ[X]) (x : ℝ) :
    HasDerivAt (polyGaussianFun c P) (polyGaussianFun c (gaussianDerivPoly c P) x) x := by
  have h1 : HasDerivAt (fun y : ℝ => P.eval (y : ℂ)) ((derivative P).eval (x : ℂ)) x :=
    (P.hasDerivAt (x : ℂ)).comp_ofReal
  have h2 : HasDerivAt (fun z : ℂ => Complex.exp (-c * z ^ 2))
      (Complex.exp (-c * (x : ℂ) ^ 2) * (-c * (2 * x))) (x : ℂ) := by
    have := ((hasDerivAt_pow 2 (x : ℂ)).const_mul (-c : ℂ)).cexp
    simpa using this
  have h := h1.mul h2.comp_ofReal
  refine h.congr_deriv ?_
  simp only [polyGaussianFun, gaussianDerivPoly, eval_sub, eval_mul, eval_C, eval_X]
  ring

/-- The `n`-th derivative of `P(x) e^{-cx²}` is again of this form. -/
theorem iteratedDeriv_polyGaussianFun (c : ℝ) (P : ℂ[X]) (n : ℕ) :
    iteratedDeriv n (polyGaussianFun c P) = polyGaussianFun c ((gaussianDerivPoly c)^[n] P) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    funext x
    exact (hasDerivAt_polyGaussianFun c _ x).deriv

/-- `P(x) e^{-cx²}` is smooth. -/
theorem contDiff_polyGaussianFun (c : ℝ) (P : ℂ[X]) : ContDiff ℝ ∞ (polyGaussianFun c P) := by
  have h1 : ContDiff ℝ ∞ fun x : ℝ => P.eval (x : ℂ) := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simpa only [eval_add] using hp.add hq
    | monomial n a =>
      simp only [eval_monomial]
      exact contDiff_const.mul (Complex.ofRealCLM.contDiff.pow n)
  have h2 : ContDiff ℝ ∞ fun x : ℝ => Complex.exp (-c * (x : ℂ) ^ 2) :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.pow 2)).cexp
  exact h1.mul h2

/-- `|x|^m e^{-cx²}` is bounded. -/
theorem exists_abs_pow_mul_exp_le (hc : 0 < c) (m : ℕ) :
    ∃ C : ℝ, ∀ x : ℝ, |x| ^ m * Real.exp (-c * x ^ 2) ≤ C := by
  have hcont : Continuous fun x : ℝ => |x| ^ m * Real.exp (-c * x ^ 2) := by fun_prop
  have hlim := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact hc (m : ℝ)
  simp only [Real.rpow_natCast] at hlim
  let f : ZeroAtInftyContinuousMap ℝ ℝ := ⟨⟨_, hcont⟩, hlim⟩
  refine ⟨‖f.toBCF‖, fun x => ?_⟩
  exact (Real.le_norm_self _).trans (f.toBCF.norm_coe_le_norm x)

/-- `|x|^k ‖P(x) e^{-cx²}‖` is bounded. -/
theorem exists_abs_pow_mul_norm_polyGaussianFun_le (hc : 0 < c) (P : ℂ[X]) (k : ℕ) :
    ∃ C : ℝ, ∀ x : ℝ, |x| ^ k * ‖polyGaussianFun c P x‖ ≤ C := by
  choose C hC using fun j => exists_abs_pow_mul_exp_le hc (k + j)
  refine ⟨∑ j ∈ P.support, ‖P.coeff j‖ * C j, fun x => ?_⟩
  have hexp : ‖Complex.exp (-c * x ^ 2)‖ = Real.exp (-c * x ^ 2) := by
    rw [Complex.norm_exp]
    congr 1
    norm_cast
  have heval : ‖P.eval (x : ℂ)‖ ≤ ∑ j ∈ P.support, ‖P.coeff j‖ * |x| ^ j := by
    rw [eval_eq_sum, sum_def]
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  rw [polyGaussianFun, norm_mul, hexp]
  calc |x| ^ k * (‖P.eval (x : ℂ)‖ * Real.exp (-c * x ^ 2))
      ≤ |x| ^ k * ((∑ j ∈ P.support, ‖P.coeff j‖ * |x| ^ j) * Real.exp (-c * x ^ 2)) := by
        gcongr
    _ = ∑ j ∈ P.support, ‖P.coeff j‖ * (|x| ^ (k + j) * Real.exp (-c * x ^ 2)) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_add]
        ring
    _ ≤ ∑ j ∈ P.support, ‖P.coeff j‖ * C j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hC j x) (norm_nonneg _)

/-- `x ↦ P(x) e^{-cx²}` as a Schwartz function, linear in the polynomial `P`. -/
noncomputable def polyGaussian (hc : 0 < c) : ℂ[X] →ₗ[ℂ] 𝓢(ℝ, ℂ) where
  toFun P :=
    { toFun := polyGaussianFun c P
      smooth' := contDiff_polyGaussianFun c P
      decay' := fun k n => by
        obtain ⟨C, hC⟩ :=
          exists_abs_pow_mul_norm_polyGaussianFun_le hc ((gaussianDerivPoly c)^[n] P) k
        refine ⟨C, fun x => ?_⟩
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_polyGaussianFun,
          Real.norm_eq_abs]
        exact hC x }
  map_add' P Q := by
    ext x
    change polyGaussianFun c (P + Q) x = polyGaussianFun c P x + polyGaussianFun c Q x
    simp [polyGaussianFun, add_mul]
  map_smul' a P := by
    ext x
    change polyGaussianFun c (a • P) x = a * polyGaussianFun c P x
    simp [polyGaussianFun, mul_assoc]

/-- The values of `polyGaussian`. -/
theorem polyGaussian_apply (hc : 0 < c) (P : ℂ[X]) (x : ℝ) :
    polyGaussian hc P x = P.eval (x : ℂ) * Complex.exp (-c * x ^ 2) := rfl

end PhysicsMath.Mathematics
