module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The width of a function and of its Fourier transform

`(∫ |f|²)² ≤ 4 ∫ (x - x₀)² |f|² · ∫ |f' - iκ₀ f|²`, with equality for Gaussians (Weyl,
Heisenberg). Pure analysis; no physical assumption is used.

## Main results
- `sq_integral_normSq_le`: **the inequality**
- `sq_integral_normSq_eq_of_gaussian`: equality if `f' = (iκ₀ - a (x - x₀)) f`
- `exists_gaussian_width`: such a function exists for every `a > 0`
-/

@[expose] public section

open MeasureTheory Complex
open scoped ComplexConjugate Real

namespace PhysicsMath.Mathematics

variable {f f' : ℝ → ℂ} {x₀ κ₀ : ℝ}

private theorem aestronglyMeasurable_of_hasDerivAt (hf : ∀ x, HasDerivAt f (f' x) x) :
    AEStronglyMeasurable f volume ∧ AEStronglyMeasurable f' volume := by
  have h : f' = deriv f := funext fun x => (hf x).deriv.symm
  refine ⟨(continuous_iff_continuousAt.2 fun x => (hf x).continuousAt).aestronglyMeasurable, ?_⟩
  rw [h]
  exact (measurable_deriv f).aestronglyMeasurable

/-- `∫ |f|² = -2 ∫ (x - x₀) Re (f̄ (f' - iκ₀ f))`, by integration by parts. -/
private theorem integral_normSq_eq_cross (hf : ∀ x, HasDerivAt f (f' x) x)
    (h0 : Integrable fun x => ‖f x‖ ^ 2) (h1 : Integrable fun x => (x - x₀) ^ 2 * ‖f x‖ ^ 2)
    (h2 : Integrable fun x => ‖f' x - I * κ₀ * f x‖ ^ 2) :
    Integrable (fun x => (x - x₀) * (conj (f x) * (f' x - I * κ₀ * f x)).re) ∧
      ∫ x, ‖f x‖ ^ 2 = -2 * ∫ x, (x - x₀) * (conj (f x) * (f' x - I * κ₀ * f x)).re := by
  obtain ⟨hm, hm'⟩ := aestronglyMeasurable_of_hasDerivAt hf
  set C : ℝ → ℝ := fun x => (x - x₀) * (conj (f x) * (f' x - I * κ₀ * f x)).re with hC
  have hx : AEStronglyMeasurable (fun x : ℝ => x - x₀) volume :=
    (continuous_id.sub continuous_const).aestronglyMeasurable
  have hCm : AEStronglyMeasurable C volume :=
    hx.mul (continuous_re.comp_aestronglyMeasurable
      ((continuous_conj.comp_aestronglyMeasurable hm).mul (hm'.sub (hm.const_mul _))))
  have hCi : Integrable C := by
    refine (h1.add h2).mono' hCm (ae_of_all _ fun x => ?_)
    rw [hC, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h := abs_re_le_norm (conj (f x) * (f' x - I * κ₀ * f x))
    rw [norm_mul, RCLike.norm_conj] at h
    refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans ?_
    simp only [Pi.add_apply, ← sq_abs (x - x₀)]
    nlinarith [two_mul_le_add_sq (|x - x₀| * ‖f x‖) ‖f' x - I * κ₀ * f x‖,
      mul_nonneg (mul_nonneg (abs_nonneg (x - x₀)) (norm_nonneg (f x)))
        (norm_nonneg (f' x - I * κ₀ * f x))]
  refine ⟨hCi, ?_⟩
  have hd : ∀ x, HasDerivAt (fun x => (x - x₀) * ‖f x‖ ^ 2) (‖f x‖ ^ 2 + 2 * C x) x := by
    intro x
    have hn : HasDerivAt (fun x => ‖f x‖ ^ 2) (2 * (conj (f x) * (f' x - I * κ₀ * f x)).re) x := by
      have h := (hf x).norm_sq
      refine h.congr_deriv ?_
      rw [Complex.inner]
      congr 1
      simp only [mul_re, mul_im, conj_re, conj_im, sub_re, sub_im, I_re, I_im, ofReal_re,
        ofReal_im]
      ring
    refine (((hasDerivAt_id x).sub_const x₀).mul hn).congr_deriv ?_
    simp only [id_eq, one_mul, hC]
    ring
  have hF : Integrable fun x => (x - x₀) * ‖f x‖ ^ 2 := by
    refine (h0.add h1).mono' (hx.mul (hm.norm.pow 2)) (ae_of_all _ fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply,
      ← one_add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith [sq_abs (x - x₀), sq_nonneg (|x - x₀| - 1)]
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hd (h0.add (hCi.const_mul 2)) hF
  rw [integral_add h0 (hCi.const_mul 2), integral_const_mul] at h
  linarith

/-- **The width of a function and of its Fourier transform**:
`(∫ |f|²)² ≤ 4 ∫ (x - x₀)² |f|² · ∫ |f' - iκ₀ f|²`. -/
theorem sq_integral_normSq_le (hf : ∀ x, HasDerivAt f (f' x) x)
    (h0 : Integrable fun x => ‖f x‖ ^ 2) (h1 : Integrable fun x => (x - x₀) ^ 2 * ‖f x‖ ^ 2)
    (h2 : Integrable fun x => ‖f' x - I * κ₀ * f x‖ ^ 2) :
    (∫ x, ‖f x‖ ^ 2) ^ 2
      ≤ 4 * (∫ x, (x - x₀) ^ 2 * ‖f x‖ ^ 2) * ∫ x, ‖f' x - I * κ₀ * f x‖ ^ 2 := by
  obtain ⟨hCi, hC⟩ := integral_normSq_eq_cross hf h0 h1 h2
  set C := ∫ x, (x - x₀) * (conj (f x) * (f' x - I * κ₀ * f x)).re with hCdef
  set A := ∫ x, (x - x₀) ^ 2 * ‖f x‖ ^ 2 with hA
  set B := ∫ x, ‖f' x - I * κ₀ * f x‖ ^ 2 with hB
  have hquad : ∀ t : ℝ, 0 ≤ A * (t * t) + 2 * C * t + B := by
    intro t
    have hle : ∀ x, 0 ≤ (x - x₀) ^ 2 * ‖f x‖ ^ 2 * (t * t)
        + (x - x₀) * (conj (f x) * (f' x - I * κ₀ * f x)).re * (2 * t)
        + ‖f' x - I * κ₀ * f x‖ ^ 2 := by
      intro x
      have h := sq_nonneg ‖((t * (x - x₀) : ℝ) : ℂ) * f x + (f' x - I * κ₀ * f x)‖
      rw [← normSq_eq_norm_sq, normSq_add, normSq_mul, normSq_ofReal, normSq_eq_norm_sq,
        normSq_eq_norm_sq] at h
      have e : (((t * (x - x₀) : ℝ) : ℂ) * f x * conj (f' x - I * κ₀ * f x)).re
          = t * (x - x₀) * (conj (f x) * (f' x - I * κ₀ * f x)).re := by
        rw [mul_assoc, re_ofReal_mul, ← conj_re (conj (f x) * _), map_mul (starRingEnd ℂ) (conj _),
          conj_conj]
      rw [e] at h
      refine h.trans_eq ?_
      ring
    have h : 0 ≤ ∫ x, ((x - x₀) ^ 2 * ‖f x‖ ^ 2 * (t * t)
        + (x - x₀) * (conj (f x) * (f' x - I * κ₀ * f x)).re * (2 * t)
        + ‖f' x - I * κ₀ * f x‖ ^ 2) := integral_nonneg hle
    have hi1 := h1.mul_const (t * t)
    have hi2 := hCi.mul_const (2 * t)
    have hi12 : Integrable fun x => (x - x₀) ^ 2 * ‖f x‖ ^ 2 * (t * t)
        + (x - x₀) * (conj (f x) * (f' x - I * κ₀ * f x)).re * (2 * t) := hi1.add hi2
    rw [integral_add hi12 h2, integral_add hi1 hi2, integral_mul_const, integral_mul_const,
      ← hA, ← hB, ← hCdef] at h
    linarith
  have h := discrim_le_zero hquad
  rw [discrim] at h
  rw [hC]
  linarith

/-- **Gaussians attain the bound**: equality holds if `f' = (iκ₀ - a (x - x₀)) f`. -/
theorem sq_integral_normSq_eq_of_gaussian {a : ℝ}
    (hf : ∀ x, HasDerivAt f ((I * κ₀ - a * (x - x₀)) * f x) x)
    (h0 : Integrable fun x => ‖f x‖ ^ 2) (h1 : Integrable fun x => (x - x₀) ^ 2 * ‖f x‖ ^ 2) :
    (∫ x, ‖f x‖ ^ 2) ^ 2 = 4 * (∫ x, (x - x₀) ^ 2 * ‖f x‖ ^ 2)
      * ∫ x, ‖(I * κ₀ - a * (x - x₀)) * f x - I * κ₀ * f x‖ ^ 2 := by
  have e : ∀ x : ℝ, (I * κ₀ - a * (x - x₀)) * f x - I * κ₀ * f x
      = ((-(a * (x - x₀)) : ℝ) : ℂ) * f x := by
    intro x
    push_cast
    ring
  have hn : ∀ x : ℝ, ‖(I * κ₀ - a * (x - x₀)) * f x - I * κ₀ * f x‖ ^ 2
      = a ^ 2 * ((x - x₀) ^ 2 * ‖f x‖ ^ 2) := by
    intro x
    rw [e, norm_mul, norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have h2 : Integrable fun x => ‖(I * κ₀ - a * (x - x₀)) * f x - I * κ₀ * f x‖ ^ 2 := by
    simp only [hn]
    exact h1.const_mul _
  have h := (integral_normSq_eq_cross (κ₀ := κ₀) hf h0 h1 h2).2
  have hc : ∀ x : ℝ, (x - x₀) * (conj (f x) * ((I * κ₀ - a * (x - x₀)) * f x - I * κ₀ * f x)).re
      = -a * ((x - x₀) ^ 2 * ‖f x‖ ^ 2) := by
    intro x
    rw [e, mul_left_comm, re_ofReal_mul, conj_mul', ← ofReal_pow, ofReal_re]
    ring
  simp only [hc, integral_const_mul] at h
  simp only [hn, integral_const_mul]
  rw [h]
  ring

/-- For every `a > 0` there is a Gaussian `f` with `f' = (iκ₀ - a (x - x₀)) f` and finite
integrals. -/
theorem exists_gaussian_width {a : ℝ} (ha : 0 < a) (x₀ κ₀ : ℝ) :
    ∃ f : ℝ → ℂ, (∀ x, f x ≠ 0) ∧ (∀ x, HasDerivAt f ((I * κ₀ - a * (x - x₀)) * f x) x)
      ∧ (Integrable fun x => ‖f x‖ ^ 2) ∧ Integrable fun x => (x - x₀) ^ 2 * ‖f x‖ ^ 2 := by
  set f : ℝ → ℂ := fun x => exp (I * κ₀ * x - a * (x - x₀) ^ 2 / 2) with hf
  have hn : ∀ x, ‖f x‖ ^ 2 = Real.exp (-a * (x - x₀) ^ 2) := by
    intro x
    have e : (I * κ₀ * x - a * (x - x₀) ^ 2 / 2 : ℂ).re = -a * (x - x₀) ^ 2 / 2 := by
      have e' : (I * κ₀ * x - a * (x - x₀) ^ 2 / 2 : ℂ)
          = ((-a * (x - x₀) ^ 2 / 2 : ℝ) : ℂ) + I * ((κ₀ * x : ℝ) : ℂ) := by
        push_cast
        ring
      rw [e', add_re, I_mul_re, ofReal_re, ofReal_im, neg_zero, add_zero]
    rw [hf]
    dsimp only
    rw [norm_exp, e, sq, ← Real.exp_add]
    ring_nf
  refine ⟨f, fun x => exp_ne_zero _, fun x => ?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun x : ℝ => I * κ₀ * x - a * (x - x₀) ^ 2 / 2 : ℝ → ℂ)
        (I * κ₀ - a * (x - x₀)) x := by
      have h2 := (hasDerivAt_id x).ofReal_comp
      have h3 := h2.sub_const (x₀ : ℂ)
      refine ((h2.const_mul (I * κ₀)).sub (((h3.pow 2).const_mul (a : ℂ)).div_const 2)).congr_deriv
        ?_
      simp only [id_eq, ofReal_one, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
      ring
    refine h1.cexp.congr_deriv ?_
    rw [mul_comm]
  · simp only [hn]
    exact (integrable_exp_neg_mul_sq ha).comp_sub_right x₀
  · simp only [hn]
    have h := integrable_rpow_mul_exp_neg_mul_sq ha (s := 2) (by norm_num)
    simp only [Real.rpow_two] at h
    exact h.comp_sub_right x₀

end PhysicsMath.Mathematics
