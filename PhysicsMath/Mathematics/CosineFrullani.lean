module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A logarithmic integral of Frullani's type

`∫_0^∞ (1 - cos ωt) e^{-aω} dω/ω = ½ log(1 + t²/a²)` for `a > 0`. Pure mathematics; no physical
assumption is used.

## Main results
- `integral_sin_mul_exp_neg`: `∫_0^∞ sin(ωt) e^{-aω} dω = t/(a² + t²)`
- `integrableOn_one_sub_cos_mul_exp_neg_div`, `integral_one_sub_cos_mul_exp_neg_div`
-/

@[expose] public section

open MeasureTheory Set Real

namespace PhysicsMath.Mathematics

variable {a : ℝ}

private theorem integrableOn_exp_neg_mul (ha : 0 < a) :
    IntegrableOn (fun x => exp (-(a * x))) (Ioi 0) := by
  simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_neg_iff_pos.2 ha) 0

/-- `∫_0^∞ sin(ωt) e^{-aω} dω = t/(a² + t²)`. -/
theorem integral_sin_mul_exp_neg (ha : 0 < a) (t : ℝ) :
    ∫ x in Ioi (0 : ℝ), sin (x * t) * exp (-(a * x)) = t / (a ^ 2 + t ^ 2) := by
  set z : ℂ := -(a : ℂ) + t * Complex.I with hz
  have zre : z.re = -a := by simp [hz]
  have zim : z.im = t := by simp [hz]
  have re : z.re < 0 := by
    rw [zre]
    exact neg_neg_iff_pos.2 ha
  have h := integral_exp_mul_complex_Ioi re 0
  have i := integrableOn_exp_mul_complex_Ioi re 0
  have im : ∀ x : ℝ, (Complex.exp (z * x)).im = sin (x * t) * exp (-(a * x)) := by
    intro x
    have re' : (z * x).re = -(a * x) := by simp [hz]
    have im' : (z * x).im = x * t := by simp [hz, mul_comm]
    rw [Complex.exp_im, re', im', mul_comm]
  have h2 := congrArg Complex.im h
  have e : (∫ x in Ioi (0 : ℝ), Complex.exp (z * x)).im
      = ∫ x in Ioi (0 : ℝ), (Complex.exp (z * x)).im := (integral_im i).symm
  rw [e] at h2
  simp only [im, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h2
  rw [h2, Complex.div_im, Complex.normSq_apply, zre, zim]
  simp only [Complex.neg_im, Complex.one_im, neg_zero, zero_mul, zero_div, Complex.neg_re,
    Complex.one_re, zero_sub]
  ring

private theorem norm_one_sub_cos_mul_exp_neg_div_le (a t : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖(1 - cos (x * t)) * exp (-(a * x)) / x‖ ≤ |t| * exp (-(a * x)) := by
  have h1 : |1 - cos (x * t)| ≤ x * |t| := by
    have h := abs_cos_sub_cos_le 0 (x * t)
    rwa [cos_zero, zero_sub, abs_neg, abs_mul, abs_of_pos hx] at h
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_exp, abs_of_pos hx, div_le_iff₀ hx]
  exact (mul_le_mul_of_nonneg_right h1 (exp_pos _).le).trans_eq (by ring)

/-- The integrand is integrable. -/
theorem integrableOn_one_sub_cos_mul_exp_neg_div (ha : 0 < a) (t : ℝ) :
    IntegrableOn (fun x => (1 - cos (x * t)) * exp (-(a * x)) / x) (Ioi 0) := by
  refine ((integrableOn_exp_neg_mul ha).const_mul |t|).mono' ?_ ?_
  · exact (Measurable.div (by fun_prop) measurable_id).aestronglyMeasurable
  · exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx =>
      norm_one_sub_cos_mul_exp_neg_div_le a t hx)

/-- **`∫_0^∞ (1 - cos ωt) e^{-aω} dω/ω = ½ log(1 + t²/a²)`**. -/
theorem integral_one_sub_cos_mul_exp_neg_div (ha : 0 < a) (t : ℝ) :
    ∫ x in Ioi (0 : ℝ), (1 - cos (x * t)) * exp (-(a * x)) / x
      = log (1 + t ^ 2 / a ^ 2) / 2 := by
  set J : ℝ → ℝ := fun s => ∫ x in Ioi (0 : ℝ), (1 - cos (x * s)) * exp (-(a * x)) / x with hJ
  have hd : ∀ s, HasDerivAt J (s / (a ^ 2 + s ^ 2)) s := by
    intro s
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
      (F := fun s x => (1 - cos (x * s)) * exp (-(a * x)) / x)
      (F' := fun s x => sin (x * s) * exp (-(a * x))) (x₀ := s)
      (bound := fun x => exp (-(a * x))) (s := univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun r =>
        (integrableOn_one_sub_cos_mul_exp_neg_div ha r).aestronglyMeasurable)
      (integrableOn_one_sub_cos_mul_exp_neg_div ha s)
      (by fun_prop : Measurable fun x => sin (x * s) * exp (-(a * x))).aestronglyMeasurable
      (ae_of_all _ fun x r _ => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_exp]
        exact mul_le_of_le_one_left (exp_pos _).le (abs_sin_le_one _))
      (integrableOn_exp_neg_mul ha)
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x (hx : 0 < x) r _ => by
        have h1 := ((((hasDerivAt_id r).const_mul x).cos.const_sub 1).mul_const
          (exp (-(a * x)))).div_const x
        refine h1.congr_deriv ?_
        simp only [id_eq]
        have := hx.ne'
        field_simp))
    exact h.2.congr_deriv (integral_sin_mul_exp_neg ha s)
  have hpos : ∀ s : ℝ, 0 < 1 + s ^ 2 / a ^ 2 := fun s => by positivity
  have hd2 : ∀ s, HasDerivAt (fun r => log (1 + r ^ 2 / a ^ 2) / 2) (s / (a ^ 2 + s ^ 2)) s := by
    intro s
    have h1 := ((((hasDerivAt_pow 2 s).div_const (a ^ 2)).const_add 1).log
      (hpos s).ne').div_const 2
    refine h1.congr_deriv ?_
    have h2 : a ^ 2 + s ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg (pow_pos ha 2) (sq_nonneg s)).ne'
    have := ha.ne'
    push_cast
    field_simp
  have hzero : ∀ s, HasDerivAt (fun r => J r - log (1 + r ^ 2 / a ^ 2) / 2) 0 s := fun s =>
    ((hd s).fun_sub (hd2 s)).congr_deriv (sub_self _)
  have h := is_const_of_deriv_eq_zero (fun s => (hzero s).differentiableAt)
    (fun s => (hzero s).deriv) t 0
  have h0 : J 0 = 0 := by simp [hJ]
  rw [h0, zero_pow two_ne_zero, zero_div, add_zero, log_one, zero_div, sub_zero,
    sub_eq_zero] at h
  exact h

end PhysicsMath.Mathematics
