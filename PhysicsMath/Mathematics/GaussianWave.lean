module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.MeanValue
public import PhysicsMath.Mathematics.GaussianSchwartz

/-!
# Gaussians with a linear term in the exponent

For `c > 0` and a complex number `b`, the function `x ↦ e^{-cx² + bx}` is a Schwartz function. It
solves `f' = (b - 2cx) f`, and every solution of this equation is a multiple of it. A solution of
`f' = (2cx - b) f` grows like `e^{cx²}`, so the only Schwartz solution is zero. Pure mathematics;
no physical assumption is used.

## Main definitions
- `gaussianWave hc b`: the Schwartz function `x ↦ e^{-cx² + bx}`

## Main results
- `eq_mul_cexp_of_hasDerivAt`: the solutions of `f' = (b - 2cx) f`
- `eq_zero_of_hasDerivAt_growing`: no Schwartz function but zero solves `f' = (2cx - b) f`
-/

@[expose] public section

open Polynomial Filter
open scoped Topology ContDiff SchwartzMap

namespace PhysicsMath.Mathematics

/-- **The solutions of `f' = (b - 2cx) f`** are the multiples of `e^{-cx² + bx}`. -/
theorem eq_mul_cexp_of_hasDerivAt {f : ℝ → ℂ} (c b : ℂ)
    (hf : ∀ x : ℝ, HasDerivAt f ((b - 2 * c * x) * f x) x) (x : ℝ) :
    f x = f 0 * Complex.exp (-c * x ^ 2 + b * x) := by
  have hg : ∀ y : ℝ, HasDerivAt (fun y : ℝ => f y * Complex.exp (c * y ^ 2 - b * y)) 0 y := by
    intro y
    have h : HasDerivAt (fun z : ℂ => Complex.exp (c * z ^ 2 - b * z))
        (Complex.exp (c * (y : ℂ) ^ 2 - b * y) * (c * (2 * y) - b)) (y : ℂ) := by
      have := (((hasDerivAt_pow 2 (y : ℂ)).const_mul c).sub
        ((hasDerivAt_id (y : ℂ)).const_mul b)).cexp
      simpa using this
    refine ((hf y).mul h.comp_ofReal).congr_deriv ?_
    ring
  have h := is_const_of_deriv_eq_zero (fun y => (hg y).differentiableAt)
    (fun y => (hg y).deriv) x 0
  rw [Complex.ofReal_zero, zero_pow two_ne_zero, mul_zero, mul_zero, sub_zero, Complex.exp_zero,
    mul_one] at h
  rw [← h, mul_assoc, ← Complex.exp_add,
    show c * (x : ℂ) ^ 2 - b * x + (-c * x ^ 2 + b * x) = 0 by ring, Complex.exp_zero, mul_one]

/-- **A Schwartz function with `f' = (2cx - b) f`, `c > 0`, is zero**: the solutions of this
equation grow like `e^{cx²}`. -/
theorem eq_zero_of_hasDerivAt_growing {c : ℝ} (hc : 0 < c) (b : ℂ) (f : 𝓢(ℝ, ℂ))
    (hf : ∀ x : ℝ, HasDerivAt f ((2 * c * x - b) * f x) x) : f = 0 := by
  have hsol : ∀ x : ℝ, f x = f 0 * Complex.exp (-(-c : ℂ) * x ^ 2 + (-b) * x) := by
    refine eq_mul_cexp_of_hasDerivAt (-(c : ℂ)) (-b) fun x => (hf x).congr_deriv ?_
    ring
  have h0 : f 0 = 0 := by
    by_contra h0
    have hlim : Tendsto (fun x : ℝ => ‖f x‖) atTop (𝓝 0) := by
      have := (zero_at_infty f).mono_left atTop_le_cocompact
      simpa using this.norm
    have hgrow : ∀ᶠ x : ℝ in atTop, ‖f 0‖ ≤ ‖f x‖ := by
      filter_upwards [eventually_ge_atTop (b.re / c), eventually_ge_atTop (0 : ℝ)] with x hx hx0
      have hre : (-(-c : ℂ) * (x : ℂ) ^ 2 + (-b) * x).re = x * (c * x - b.re) := by
        rw [neg_neg, ← Complex.ofReal_pow, Complex.add_re, Complex.re_ofReal_mul,
          Complex.ofReal_re, Complex.re_mul_ofReal, Complex.neg_re]
        ring
      rw [hsol x, norm_mul, Complex.norm_exp, hre]
      refine le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (mul_nonneg hx0 ?_))
      rw [div_le_iff₀ hc] at hx
      linarith
    exact h0 (norm_le_zero_iff.mp (ge_of_tendsto hlim hgrow))
  ext x
  rw [hsol x, h0, zero_mul, zero_apply]

/-- The polynomial factor of the derivative of `P(x) e^{-cx² + bx}`. -/
noncomputable def waveDerivPoly (c : ℝ) (b : ℂ) (P : ℂ[X]) : ℂ[X] :=
  derivative P + (C b - C (2 * c : ℂ) * X) * P

private theorem hasDerivAt_wave (c : ℝ) (b : ℂ) (P : ℂ[X]) (x : ℝ) :
    HasDerivAt (fun y : ℝ => P.eval (y : ℂ) * Complex.exp (-c * y ^ 2 + b * y))
      ((waveDerivPoly c b P).eval (x : ℂ) * Complex.exp (-c * x ^ 2 + b * x)) x := by
  have h1 : HasDerivAt (fun y : ℝ => P.eval (y : ℂ)) ((derivative P).eval (x : ℂ)) x :=
    (P.hasDerivAt (x : ℂ)).comp_ofReal
  have h2 : HasDerivAt (fun z : ℂ => Complex.exp (-c * z ^ 2 + b * z))
      (Complex.exp (-c * (x : ℂ) ^ 2 + b * x) * (-c * (2 * x) + b)) (x : ℂ) := by
    have := (((hasDerivAt_pow 2 (x : ℂ)).const_mul (-c : ℂ)).add
      ((hasDerivAt_id (x : ℂ)).const_mul b)).cexp
    simpa using this
  refine (h1.mul h2.comp_ofReal).congr_deriv ?_
  simp only [waveDerivPoly, eval_add, eval_mul, eval_sub, eval_C, eval_X]
  ring

private theorem iteratedDeriv_wave (c : ℝ) (b : ℂ) (n : ℕ) :
    iteratedDeriv n (fun y : ℝ => Complex.exp (-c * y ^ 2 + b * y))
      = fun y : ℝ => ((waveDerivPoly c b)^[n] 1).eval (y : ℂ)
        * Complex.exp (-c * y ^ 2 + b * y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    funext x
    exact (hasDerivAt_wave c b _ x).deriv

private theorem exists_wave_le {c : ℝ} (hc : 0 < c) (b : ℂ) (P : ℂ[X]) (k : ℕ) :
    ∃ C : ℝ, ∀ x : ℝ,
      |x| ^ k * ‖P.eval (x : ℂ) * Complex.exp (-c * x ^ 2 + b * x)‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_abs_pow_mul_norm_polyGaussianFun_le (half_pos hc) P k
  refine ⟨C * Real.exp (b.re ^ 2 / (2 * c)), fun x => ?_⟩
  have hsplit : Complex.exp (-c * x ^ 2 + b * x)
      = Complex.exp (-(c / 2 : ℝ) * x ^ 2)
        * Complex.exp (-(c / 2 : ℝ) * x ^ 2 + b * x) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hre : (-(c / 2 : ℝ) * (x : ℂ) ^ 2 + b * x).re = -(c / 2) * x ^ 2 + b.re * x := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_pow, Complex.add_re, Complex.re_ofReal_mul,
      Complex.ofReal_re, Complex.re_mul_ofReal]
  have hle : ‖Complex.exp (-(c / 2 : ℝ) * x ^ 2 + b * x)‖ ≤ Real.exp (b.re ^ 2 / (2 * c)) := by
    rw [Complex.norm_exp, hre, Real.exp_le_exp]
    have key : 0 ≤ (c * x - b.re) ^ 2 / (2 * c) := by positivity
    have : (c * x - b.re) ^ 2 / (2 * c) = c / 2 * x ^ 2 - b.re * x + b.re ^ 2 / (2 * c) := by
      field_simp
      ring
    linarith
  rw [hsplit, ← mul_assoc, norm_mul, ← mul_assoc]
  exact mul_le_mul (hC x) hle (norm_nonneg _)
    ((mul_nonneg (pow_nonneg (abs_nonneg x) k) (norm_nonneg _)).trans (hC x))

/-- The Schwartz function `x ↦ e^{-cx² + bx}`, for `c > 0`. -/
noncomputable def gaussianWave {c : ℝ} (hc : 0 < c) (b : ℂ) : 𝓢(ℝ, ℂ) where
  toFun x := Complex.exp (-c * x ^ 2 + b * x)
  smooth' := ((contDiff_const.mul (Complex.ofRealCLM.contDiff.pow 2)).add
    (contDiff_const.mul Complex.ofRealCLM.contDiff)).cexp
  decay' k n := by
    obtain ⟨C, hC⟩ := exists_wave_le hc b ((waveDerivPoly c b)^[n] 1) k
    refine ⟨C, fun x => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_wave, Real.norm_eq_abs]
    exact hC x

/-- The values of `gaussianWave`. -/
theorem gaussianWave_apply {c : ℝ} (hc : 0 < c) (b : ℂ) (x : ℝ) :
    gaussianWave hc b x = Complex.exp (-c * x ^ 2 + b * x) := rfl

/-- The derivative of `e^{-cx² + bx}` is `(b - 2cx) e^{-cx² + bx}`. -/
theorem hasDerivAt_gaussianWave {c : ℝ} (hc : 0 < c) (b : ℂ) (x : ℝ) :
    HasDerivAt (gaussianWave hc b) ((b - 2 * c * x) * gaussianWave hc b x) x := by
  have h := hasDerivAt_wave c b 1 x
  simp only [eval_one, one_mul] at h
  refine h.congr_deriv ?_
  simp only [waveDerivPoly, derivative_one, zero_add, mul_one, eval_sub, eval_mul, eval_C,
    eval_X, gaussianWave_apply]

end PhysicsMath.Mathematics
