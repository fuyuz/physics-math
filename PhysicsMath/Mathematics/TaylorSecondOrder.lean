module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.Mathematics.PartialDeriv
public import PhysicsMath.Mathematics.Radius

/-!
# Taylor's theorem to first order with a bound of the remainder

If the second derivative of `f` satisfies `|D²f(z)(v, v)| ≤ M |v|²` in the ball of radius `s`, then
`|f(y) - f(0) - y·∇f(0)| ≤ M |y|²/2` there. Pure mathematics.

## Main results
- `abs_sub_sub_fderiv_le`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

variable {d : ℕ} {f : (Fin d → ℝ) → ℝ} {y : Fin d → ℝ} {M s : ℝ}

/-- **First order Taylor formula with remainder** in a ball. -/
theorem abs_sub_sub_fderiv_le (hf : ContDiff ℝ 2 f)
    (h : ∀ z, radius z ≤ s → ∀ v, |fderiv ℝ (fderiv ℝ f) z v v| ≤ M * radius v ^ 2)
    (hy : radius y ≤ s) :
    |f y - f 0 - ∑ i, y i * partialDeriv i f 0| ≤ M / 2 * radius y ^ 2 := by
  have h1 : Differentiable ℝ f := hf.differentiable two_ne_zero
  have h2 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hline : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => τ • y) y τ := fun τ => by
    simpa using (hasDerivAt_id τ).smul_const y
  have hg : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => f (τ • y)) (fderiv ℝ f (τ • y) y) τ := fun τ =>
    (h1 _).hasFDerivAt.comp_hasDerivAt τ (hline τ)
  have hg' : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => fderiv ℝ f (τ • y) y)
      (fderiv ℝ (fderiv ℝ f) (τ • y) y y) τ := fun τ => by
    have := (h2 _).hasFDerivAt.comp_hasDerivAt τ (hline τ)
    simpa using this.clm_apply (hasDerivAt_const τ y)
  set G : ℝ → ℝ := fun τ => f (τ • y) + (1 - τ) * fderiv ℝ f (τ • y) y with hG
  have hG' : ∀ τ, HasDerivAt G ((1 - τ) * fderiv ℝ (fderiv ℝ f) (τ • y) y y) τ := fun τ => by
    refine ((hg τ).add (((hasDerivAt_id τ).const_sub 1).mul (hg' τ))).congr_deriv ?_
    simp only [id]
    ring
  have hc : Continuous fun τ : ℝ => (1 - τ) * fderiv ℝ (fderiv ℝ f) (τ • y) y y := by
    have : Continuous (fderiv ℝ (fderiv ℝ f)) :=
      (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
    fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun τ _ => hG' τ)
    (hc.intervalIntegrable _ _)
  have hbound : ‖∫ τ in (0 : ℝ)..1, (1 - τ) * fderiv ℝ (fderiv ℝ f) (τ • y) y y‖
      ≤ ∫ τ in (0 : ℝ)..1, (1 - τ) * (M * radius y ^ 2) := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (MeasureTheory.ae_of_all _ fun τ hτ => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have h1τ : 0 ≤ 1 - τ := sub_nonneg.2 hτ.2
    rw [norm_mul, Real.norm_of_nonneg h1τ, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left (h _ ?_ y) h1τ
    rw [radius_smul, abs_of_pos hτ.1]
    exact (mul_le_of_le_one_left (radius_nonneg y) hτ.2).trans hy
  have hI : ∫ τ in (0 : ℝ)..1, (1 - τ) * (M * radius y ^ 2) = M / 2 * radius y ^ 2 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_comp_sub_left
      (fun τ : ℝ => τ), integral_id]
    ring
  rw [hint, hI, Real.norm_eq_abs] at hbound
  have e : G 1 - G 0 = f y - f 0 - ∑ i, y i * partialDeriv i f 0 := by
    have h0 : fderiv ℝ f 0 y = ∑ i, y i * partialDeriv i f 0 := by
      rw [fderiv_apply_eq_sum]
      simp only [smul_eq_mul]
    simp only [hG, one_smul, zero_smul, sub_self, zero_mul, add_zero, sub_zero, one_mul, h0]
    ring
  rwa [e] at hbound

end PhysicsMath.Mathematics
